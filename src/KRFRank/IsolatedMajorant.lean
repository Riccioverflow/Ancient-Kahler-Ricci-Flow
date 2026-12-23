import KRFRank.LocalizationPoints

/-! # Estimates for lower residues and for complements of open neighborhoods -/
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

variable [CompactSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]

theorem isolated_majorant (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1)
    (h : ∀ x (v : V x) (b : ℝ), v ≠ 0 → Weight g x v b → |b| < 1)
    {k m : ℕ} (hm : Rk = 2*m) (hi : k < m)
    (hr : ∀ y ∈ criticalLevel g f (f x), Module.finrank ℝ (weightSpace g y 0) = 0)
    (hP : ContDiff ℝ ∞ P) :
    MajorizedAt (μg g) (residue g f P k) x := by
  let D := k+1
  have hD : 0 < D := Nat.succ_pos _
  let s : ℝ := (D:ℝ)-1/2
  have hs' : 0 ≤ s := by
    have hh : (1:ℝ) ≤ D := by exact_mod_cast hD
    unfold s; linarith
  have ht (y) (hy : y ∈ criticalLevel g f (f x)) :
      2*s+1/2 < (Rk : ℝ) - Module.finrank ℝ (weightSpace g y 0) := by
    have hh : 2*D + Module.finrank ℝ (weightSpace g y 0) ≤ Rk := by
      have hu := hr y hy
      unfold D
      omega
    have hh' : 2*(D:ℝ) + Module.finrank ℝ (weightSpace g y 0) ≤ Rk := by exact_mod_cast hh
    unfold s
    linarith
  obtain ⟨B,K,hB,hB',hK⟩ := level_power hk hb hs h hs' ht
  let C := |P (f x) * coeff g x k| + 1
  have hc : 0 ≤ C := by unfold C; positivity
  have hu : Continuous (fun y => |P (f y) * coeff g y k|) :=
    ((hP.continuous.comp f.contMDiff.continuous).mul (coeff_cont g k)).abs
  refine pole_majorant hD (show k+1 = 0+D from (zero_add _).symm) hc hB hK ?_
  filter_upwards [hB' x rfl,hu.continuousAt.eventually
    (gt_mem_nhds (show |P (f x) * coeff g x k| < C from lt_add_of_pos_right _ one_pos))]
    with y hy hd
  exact ⟨hy.le,by simpa using hd.le⟩

theorem majorant_compl {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [CompactSpace Z]
    [BorelSpace Z] {μ : Measure Z} {F : ℝ → Z → ℝ} {U : Set Z}
    (hU : IsOpen U) (hi : ∀ ε, 0 < ε → Integrable (F ε) μ)
    (hl : ∀ x, x ∉ U → MajorizedAt μ F x) :
    Tendsto (fun ε => ∫ y in Uᶜ, F ε y ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let B := fun ε => Uᶜ.indicator (F ε)
  have hB (ε) (hε : 0 < ε) : Integrable (B ε) μ :=
    (hi ε hε).indicator hU.measurableSet.compl
  simp_rw [← integral_indicator hU.measurableSet.compl]
  apply majorant_limit hB
  intro x
  by_cases hx : x ∈ U
  · refine ⟨fun _ _ => 0,0,fun _ _ => by simp,?_⟩
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [B,hy]
  obtain ⟨W,C,hW,hL⟩ := hl x hx
  refine ⟨W,C,hW,?_⟩
  filter_upwards [hL] with y hy
  intro ε hε he
  by_cases h : y ∈ U
  · simpa [B,h] using mul_nonneg (Real.sqrt_nonneg ε) ((hW ε hε).2.2 y)
  simpa [B,h] using hy ε hε he

end AncientKRF.Soliton.Newton
end
