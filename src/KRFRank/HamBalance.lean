import KRFRank.HamTransform
import KRFRank.RegularLimit
import KRFRank.RegularMajorant

/-! # Integrating the regularized Newton identity for a real holomorphy potential -/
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

def regularPart (g : SmoothRiemannianMetric I₁ M) (f : SF) (P : ℝ → ℝ)
    (k : ℕ) (ε : ℝ) (x : M) : ℝ :=
  P (f x) * (gradSq g f x+ε)⁻¹ ^ (k+1) * pairing g f k x

def errorPart (g : SmoothRiemannianMetric I₁ M) (f : SF) (P : ℝ → ℝ)
    (k : ℕ) (ε : ℝ) (x : M) : ℝ :=
  ε * (P (f x) * (gradSq g f x+ε)⁻¹ ^ (k+1)) * coef g f x k

theorem div_balance (hk : IsKahler g J) (hs : HolField g J (gradG g f))
    (hP : ContDiff ℝ ∞ P) (hε : 0 < ε) (k : ℕ) (x : M) :
    divergenceG g (weighted (smoothMultiplier g f hP hε k) (current g f k)) x =
      regularPart g f (deriv P) k ε x +
        2*((k:ℝ)+1) * (regularPart g f P (k+1) ε x + errorPart g f P (k+1) ε x) := by
  rw [div_weighted,smooth_multiplier_deriv,current_deriv,square_current,div_current hk hs]
  have he : (gradSq g f x+ε)⁻¹ ^ (k+2) * (gradSq g f x+ε) =
      (gradSq g f x+ε)⁻¹ ^ (k+1) := by
    rw [pow_succ,mul_assoc,inv_mul_cancel₀ (add_pos_of_nonneg_of_pos
      (gradSq_nonneg g f x) hε).ne',mul_one]
  have hw : smoothMultiplier g f hP hε k x = P (f x) * (gradSq g f x+ε)⁻¹ ^ (k+1) := rfl
  rw [hw]
  unfold regularPart errorPart
  linear_combination -2 * ((k:ℝ)+1) * coef g f x (k+1) * P (f x) * he

variable [CompactSpace M]

theorem regularPart_integrable (hP : ContDiff ℝ ∞ P) (hε : 0 < ε) (k : ℕ) :
    Integrable (regularPart g f P k ε) (μg g) :=
  int_of_cont g ((smoothMultiplier g f hP hε k).contMDiff.continuous.mul
    (Metric.contMDiff_metric_inner g (gradG g f) (current g f k)).continuous)

omit [T2Space M] [CompactSpace M] in
theorem coef_cont (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) :
    Continuous (fun x => coef g f x k) := by
  cases k with
  | zero => exact continuous_const
  | succ j => exact (normalizedTrace (compose (newton g f j) (hess g f)) j).contMDiff.continuous

theorem errorPart_integrable (hP : ContDiff ℝ ∞ P) (hε : 0 < ε) (k : ℕ) :
    Integrable (errorPart g f P k ε) (μg g) :=
  int_of_cont g (((continuous_const (y := ε)).mul
    (smoothMultiplier g f hP hε k).contMDiff.continuous).mul (coef_cont g f k))

variable {k D l : ℕ} {C K : ℝ}

theorem error_pole_bound (hD : 0 < D) (hk : k+1 = l+D)
    (hC : 0 ≤ C) (hB : ∀ y : M, 0 ≤ B y)
    (hm : ∀ ε : ℝ, 0 < ε → (∫ y, Newton.pole ((D:ℝ)-1/2) ε (B y) ∂μg g) ≤ K)
    (hn : ∀ᶠ y in 𝓝 x, B y ≤ gradSq g f y ∧
      |P (f y)*coef g f y k| ≤ C * (gradSq g f y)^l) :
    MajorizedAt (μg g) (errorPart g f P k) x := by
  let s := (D:ℝ)-1/2
  have hs : 0 ≤ s := by
    have hh : (1:ℝ) ≤ D := by exact_mod_cast hD
    unfold s; linarith
  let W := fun ε y => C * Newton.pole s ε (B y)
  refine ⟨W,C*K,fun ε hε => ?_,?_⟩
  · have hi : Integrable (fun y => Newton.pole s ε (B y)) (μg g) :=
      int_of_cont g (inversePower hB hε s).contMDiff.continuous
    refine ⟨hi.const_mul C,?_,fun y => mul_nonneg hC
      (Real.rpow_nonneg (add_nonneg (hB y) hε.le) _)⟩
    unfold W
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hm ε hε) hC
  filter_upwards [hn] with y hy
  intro ε hε _
  exact (residue_scalar (gradSq_nonneg g f y) hε hC hk hy.2).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (add_pos_of_nonneg_of_pos (hB y) hε)
        (add_le_add_left hy.1 ε) (neg_nonpos.mpr hs)) hC) (Real.sqrt_nonneg _))

theorem regular_bound (hP : ContDiff ℝ ∞ P) (hx : gradFun g f x ≠ 0) (k : ℕ) :
    MajorizedAt (μg g) (errorPart g f P k) x := by
  let b := gradSq g f x / 2
  have hq : 0 < gradSq g f x := g.pos _ _ hx
  have hb : 0 < b := half_pos hq
  let B : SF := ⟨fun _ => b,contMDiff_const⟩
  let s := ((k+1:ℕ):ℝ)-1/2
  have hs : 0 ≤ s := by unfold s; push_cast; linarith
  let C := |P (f x) * coef g f x k| + 1
  have hc : 0 ≤ C := by unfold C; positivity
  have hB : ∀ y : M, 0 ≤ B y := fun _ => hb.le
  refine error_pole_bound (D := k+1) (l := 0) (Nat.succ_pos _) (zero_add _).symm hc hB
    (K := ∫ _y : M, b^(-s) ∂μg g) ?_ ?_
  · intro ε hε
    apply integral_mono (int_of_cont g (inversePower hB hε s).contMDiff.continuous)
      (int_of_cont g continuous_const)
    exact fun _ => Real.rpow_le_rpow_of_nonpos hb (le_add_of_nonneg_right hε.le)
      (neg_nonpos.mpr hs)
  have hu : Continuous (fun y => |P (f y) * coef g f y k|) :=
    ((hP.continuous.comp f.contMDiff.continuous).mul (coef_cont g f k)).abs
  filter_upwards [(gradSq_smooth g f).continuous.continuousAt.eventually
    (lt_mem_nhds (half_lt_self hq)),hu.continuousAt.eventually
    (gt_mem_nhds (show |P (f x) * coef g f x k| < C from lt_add_of_pos_right _ one_pos))] with y hy hy'
  refine ⟨hy.le,?_⟩
  rw [pow_zero,mul_one]
  exact hy'.le

variable [SigmaCompactSpace M]

theorem balance_integral (hk : IsKahler g J) (hs : HolField g J (gradG g f)) (hP : ContDiff ℝ ∞ P) (hε : 0 < ε) (k : ℕ) :
    (∫ x, regularPart g f (deriv P) k ε x ∂μg g) = -(2*((k:ℝ)+1)) *
      ((∫ x, regularPart g f P (k+1) ε x ∂μg g) +
       (∫ x, errorPart g f P (k+1) ε x ∂μg g)) := by
  have he := funext (div_balance hk hs hP hε k)
  have ha := Global.integral_divergence_eq_zero_of_compact g
    (weighted (smoothMultiplier g f hP hε k) (current g f k))
  have h₁ := regularPart_integrable (g := g) (f := f) hP hε (k+1)
  have h₂ := errorPart_integrable (g := g) (f := f) hP hε (k+1)
  have h₃ : Integrable (fun x => regularPart g f P (k+1) ε x + errorPart g f P (k+1) ε x)
      (μg g) := h₁.add h₂
  rw [he,integral_add (regularPart_integrable (f := f) (contDiff_infty_iff_deriv.mp hP).2 hε k)
    (h₃.const_mul _),integral_const_mul,integral_add h₁ h₂] at ha
  linarith only [ha]

variable {m : ℕ}

theorem balance_limit (hk : IsKahler g J) (hs : HolField g J (gradG g f)) (hm : Rk = 2*m) (hP : ContDiff ℝ ∞ P)
    (hr : ∀ k i : ℕ, k+i = m →
      Tendsto (fun ε => ∫ x, errorPart g f (iteratedDeriv i P) k ε x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 0)) (k i : ℕ) (hi : k+i = m) :
    Tendsto (fun ε => ∫ x, regularPart g f (iteratedDeriv i P) k ε x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
  induction i generalizing k with
  | zero =>
    have ht (x : M) : current g f k x = 0 :=
      newton_top hk hs (m := k) (by omega) x (gradG g f x)
    simp [regularPart,pairing,ht]
  | succ i ih =>
    have hl := ((ih (k+1) (by omega)).add (hr (k+1) i (by omega))).const_mul (-(2*((k:ℝ)+1)))
    rw [add_zero,mul_zero] at hl
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [iteratedDeriv_succ]
    exact (balance_integral hk hs (smooth_deriv_iter hP i) hε k).symm

theorem moment_limit (hk : IsKahler g J) (hs : HolField g J (gradG g f)) (hm : Rk = 2*m) (hP : ContDiff ℝ ∞ P)
    (hr : ∀ k i : ℕ, k+i = m →
      Tendsto (fun ε => ∫ x, errorPart g f (iteratedDeriv i P) k ε x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 0)) :
    (∫ x, iteratedDeriv m P (f x) ∂μg g) = 0 := by
  have ht := (balance_limit hk hs hm hP hr 0 m (zero_add m)).add (hr 0 m (zero_add m))
  rw [add_zero] at ht
  refine tendsto_nhds_unique tendsto_const_nhds (ht.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  rw [← integral_add (regularPart_integrable (smooth_deriv_iter hP m) hε' 0)
    (errorPart_integrable (smooth_deriv_iter hP m) hε' 0)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hh : pairing g f 0 x = gradSq g f x := rfl
  change regularPart g f (iteratedDeriv m P) 0 ε x + errorPart g f (iteratedDeriv m P) 0 ε x =
    iteratedDeriv m P (f x)
  rw [regularPart,errorPart,hh,coef,zero_add,pow_one]
  have hn := (add_pos_of_nonneg_of_pos (gradSq_nonneg g f x) hε').ne'
  field_simp

end AncientKRF.Soliton.Hamiltonian
end
