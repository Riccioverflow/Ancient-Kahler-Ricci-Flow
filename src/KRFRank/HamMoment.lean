import KRFRank.HamBalance
import KRFRank.HamTransverse
import KRFRank.RootIntegral

/-! # Vanishing of polynomial moments with prescribed multiplicities at the critical levels -/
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


structure Controlled (g : SmoothRiemannianMetric I₁ M) (f : SF) : Prop where
  small : ∀ x (v : V x) (a : ℝ), v ≠ 0 → Eigen g f x v a → |a| < 1
  finite : ((f : M → ℝ) '' {z | gradFun g f z = 0}).Finite
  control : ∀ x, gradFun g f x = 0 →
    ∃ C > (0:ℝ), ∀ᶠ y in 𝓝 x, |f y - f x| ≤ C * gradSq g f y

variable [CompactSpace M] [SigmaCompactSpace M]

theorem level_estimate (hk : IsKahler g J) (h : Controlled g f)
    (hs' : 0 ≤ s) (hr : ∀ x ∈ criticalLevel g f a,
      2*s+1/2 < (Rk : ℝ) - Module.finrank ℝ (space g f x 0)) :
    ∃ (B : SF) (C : ℝ), (∀ y : M, 0 ≤ B y) ∧
      (∀ y, f y = a → (B : M → ℝ) =ᶠ[𝓝 y] gradSq g f) ∧
      ∀ ε : ℝ, 0 < ε → (∫ x, Newton.pole s ε (B x) ∂μg g) ≤ C := by
  obtain ⟨B,hB,hz,he⟩ := level_denominator g f (h.finite) a
  obtain ⟨k,hk'⟩ := projected_uniform hk h.small hr
  let X := projected g f k
  have hd := (Local.divergence_g_contMDiff g X).continuous
  have h₀ (x) (hx : B x = 0) : ∀ᶠ y in 𝓝 x, 2*s+1/2 ≤ divergenceG g X y ∧
      mvfderiv I₁ (B : M → ℝ) y (X y) ≤ 2*B y := by
    have hu : 2*s+1/2 < divergenceG g X x := hk' x (hz x hx)
    have he' : ∀ᶠ y in 𝓝 x, (B : M → ℝ) =ᶠ[𝓝 y] gradSq g f :=
      (he x (hz x hx).2).eventuallyEq_nhds
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hu),he'] with y hy hq
    refine ⟨hy.le,?_⟩
    have hd' : mvfderiv I₁ (B : M → ℝ) y = mvfderiv I₁ (gradSq g f) y :=
      hq.mfderiv_eq (I := I₁) (I' := 𝓘(ℝ,ℝ))
    rw [hd',hq.eq_of_nhds]
    exact projected_estimate y k
  obtain ⟨C,hC⟩ := power_bound g hB X hs' h₀
  exact ⟨B,C,hB,he,hC⟩

theorem critical_bound (hk : IsKahler g J) (h : Controlled g f)
    (hx : gradFun g f x = 0)
    {k i m z : ℕ} (hm : Rk = 2*m) (hi : k+i = m) (hz : z < m)
    (hr : ∀ y ∈ criticalLevel g f (f x), Module.finrank ℝ (space g f y 0) ≤ 2*z)
    (hP : SmoothRoot P (f x) (z+1)) :
    MajorizedAt (μg g) (errorPart g f (iteratedDeriv i P) k) x := by
  let D := min (m-z) (k+1)
  let l := z+1-i
  have he : k+1 = l+D := by unfold l D; omega
  have hD : 0 < D := by unfold D; omega
  let s : ℝ := (D:ℝ)-1/2
  have hs' : 0 ≤ s := by
    have hh : (1:ℝ) ≤ D := by exact_mod_cast hD
    unfold s; linarith
  have ht (y) (hy : y ∈ criticalLevel g f (f x)) :
      2*s+1/2 < (Rk : ℝ) - Module.finrank ℝ (space g f y 0) := by
    have hh : 2*D + Module.finrank ℝ (space g f y 0) ≤ Rk := by
      have hu := hr y hy
      unfold D
      omega
    have hh' : 2*(D:ℝ) + Module.finrank ℝ (space g f y 0) ≤ Rk := by exact_mod_cast hh
    unfold s
    linarith
  obtain ⟨B,K,hB,hB',hK⟩ := level_estimate hk h hs' ht
  obtain ⟨A,hA,hA'⟩ := h.control x hx
  obtain ⟨R,hR,hR'⟩ := hP.iter i
  let C := |R (f x) * coef g f x k| + 1
  have hc : 0 ≤ C := by unfold C; positivity
  have hu : Continuous (fun y => |R (f y) * coef g f y k|) :=
    ((hR.continuous.comp f.contMDiff.continuous).mul (coef_cont g f k)).abs
  refine error_pole_bound hD he (show 0 ≤ A^l * C by positivity) hB hK ?_
  filter_upwards [hB' x rfl,hA',hu.continuousAt.eventually
    (gt_mem_nhds (show |R (f x) * coef g f x k| < C from lt_add_of_pos_right _ one_pos))]
    with y hy hy' hd
  refine ⟨hy.le,?_⟩
  rw [hR',mul_assoc,abs_mul,abs_pow]
  have hh := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy' l) hd.le
    (abs_nonneg _) (pow_nonneg (mul_nonneg hA.le (gradSq_nonneg g f y)) _)
  rw [mul_pow,mul_right_comm] at hh
  exact hh

theorem root_moment (hk : IsKahler g J) (hs : HolField g J (gradG g f)) (h : Controlled g f)
    {m : ℕ} (hd : Rk = 2*m) (hP : ContDiff ℝ ∞ P)
    (hz : ∀ x, gradFun g f x = 0 → ∃ z : ℕ, z < m ∧
      (∀ y ∈ criticalLevel g f (f x), Module.finrank ℝ (space g f y 0) ≤ 2*z) ∧
      SmoothRoot P (f x) (z+1)) :
    (∫ x, iteratedDeriv m P (f x) ∂μg g) = 0 := by
  refine moment_limit hk hs hd hP ?_
  intro k i hi
  have h₁ (ε : ℝ) (hε : 0 < ε) :
      Integrable (errorPart g f (iteratedDeriv i P) k ε) (μg g) :=
    errorPart_integrable (smooth_deriv_iter hP i) hε k
  have h₂ (x : M) : MajorizedAt (μg g) (errorPart g f (iteratedDeriv i P) k) x := by
    by_cases hx : gradFun g f x = 0
    · obtain ⟨z,hz',hr,hp⟩ := hz x hx
      exact critical_bound hk h hx hd hi hz' hr hp
    exact regular_bound (smooth_deriv_iter hP i) hx k
  exact majorant_limit h₁ h₂

end AncientKRF.Soliton.Hamiltonian
end
