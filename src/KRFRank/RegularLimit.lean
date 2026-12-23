import KRFRank.RegularIntegral

/-! # Vanishing of the test integral from vanishing of all regularization remainders -/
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


open MeasureTheory DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₁ M
variable {s ε a : ℝ} {B : C^∞⟮𝓘(ℝ,E),M;ℝ⟯} {P : ℝ → ℝ}

variable [CompactSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {m : ℕ}

theorem regular_limit (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hm : Rk = 2*m) (hP : ContDiff ℝ ∞ P)
    (hr : ∀ k i : ℕ, k+i = m →
      Tendsto (fun ε => ∫ x, residue g f (iteratedDeriv i P) k ε x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 0)) (k i : ℕ) (hi : k+i = m) :
    Tendsto (fun ε => ∫ x, regularTerm g f (iteratedDeriv i P) k ε x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  induction i generalizing k with
  | zero =>
    have ht (x : M) : flux g f k x = 0 :=
      transform_top hk hb (m := k) (by omega) x (gradG g f x)
    simp [regularTerm,response,ht]
  | succ i ih =>
    have hl := ((ih (k+1) (by omega)).add (hr (k+1) i (by omega))).const_mul (-(2*((k:ℝ)+1)))
    rw [add_zero,mul_zero] at hl
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [iteratedDeriv_succ]
    exact (regular_integral hk hb hs (smooth_deriv_iter hP i) hε k).symm

theorem integral_vanishes (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hm : Rk = 2*m) (hP : ContDiff ℝ ∞ P)
    (hr : ∀ k i : ℕ, k+i = m →
      Tendsto (fun ε => ∫ x, residue g f (iteratedDeriv i P) k ε x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 0)) :
    (∫ x, iteratedDeriv m P (f x) ∂μg g) = 0 := by
  have ht := (regular_limit hk hb hs hm hP hr 0 m (zero_add m)).add (hr 0 m (zero_add m))
  rw [add_zero] at ht
  refine tendsto_nhds_unique tendsto_const_nhds (ht.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  rw [← integral_add (regular_integrable (smooth_deriv_iter hP m) hε' 0)
    (residue_integrable (smooth_deriv_iter hP m) hε' 0)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hh : response g f 0 x = gradSq g f x := rfl
  change regularTerm g f (iteratedDeriv m P) 0 ε x + residue g f (iteratedDeriv m P) 0 ε x =
    iteratedDeriv m P (f x)
  rw [regularTerm,residue,hh,coeff,zero_add,pow_one]
  have hn := (add_pos_of_nonneg_of_pos (gradSq_nonneg g f x) hε').ne'
  field_simp

end AncientKRF.Soliton.Newton
end
