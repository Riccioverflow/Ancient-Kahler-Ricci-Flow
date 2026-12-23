import KRFRank.RootIntegral

/-! # Propagating the top residue through the Newton integral recurrence -/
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

variable {C : ℝ}

theorem combined_limit (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hm : Rk = 2*m) (hP : ContDiff ℝ ∞ P)
    (hr : ∀ k i : ℕ, k+i = m → k < m →
      Tendsto (fun ε => ∫ x, residue g f (iteratedDeriv i P) k ε x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 0))
    (ht : Tendsto (fun ε => ∫ x, residue g f P m ε x ∂μg g) (𝓝[>] (0:ℝ)) (𝓝 C))
    (k i : ℕ) (hi : k+i = m) :
    Tendsto (fun ε => (∫ x, regularTerm g f (iteratedDeriv i P) k ε x ∂μg g) +
      ∫ x, residue g f (iteratedDeriv i P) k ε x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 ((-2)^i * m.factorial / k.factorial * C)) := by
  induction i generalizing k with
  | zero =>
    simp only [Nat.add_zero] at hi
    subst k
    have hz (x : M) : flux g f m x = 0 :=
      transform_top hk hb hm x (gradG g f x)
    have hn : (m.factorial : ℝ) ≠ 0 := by positivity
    simpa [regularTerm,response,hz,hn] using ht
  | succ i ih =>
    have hl := ((ih (k+1) (by omega)).const_mul (-(2*((k:ℝ)+1)))).add
      (hr k (i+1) hi (by omega))
    have he : -(2*((k:ℝ)+1)) * ((-2)^i * (m.factorial:ℝ) / (k+1).factorial * C) + 0 =
        (-2)^(i+1) * m.factorial / k.factorial * C := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,pow_succ]
      field_simp
      ring
    rw [he] at hl
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [iteratedDeriv_succ]
    exact congrArg (· + _) (regular_integral hk hb hs (smooth_deriv_iter hP i) hε k).symm

theorem integral_residue (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hm : Rk = 2*m) (hP : ContDiff ℝ ∞ P)
    (hr : ∀ k i : ℕ, k+i = m → k < m →
      Tendsto (fun ε => ∫ x, residue g f (iteratedDeriv i P) k ε x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 0))
    (ht : Tendsto (fun ε => ∫ x, residue g f P m ε x ∂μg g) (𝓝[>] (0:ℝ)) (𝓝 C)) :
    (∫ x, iteratedDeriv m P (f x) ∂μg g) = (-2)^m * m.factorial * C := by
  have hu := combined_limit hk hb hs hm hP hr ht 0 m (zero_add m)
  rw [Nat.factorial_zero,Nat.cast_one,div_one] at hu
  refine tendsto_nhds_unique tendsto_const_nhds (hu.congr' ?_)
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
