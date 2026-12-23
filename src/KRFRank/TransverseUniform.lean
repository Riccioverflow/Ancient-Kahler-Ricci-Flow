import KRFRank.TransverseLimit
import KRFRank.TransverseEstimate

/-! # A single transverse field for a compact critical level -/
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


variable {r : ℝ}

theorem transverse_mono (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hz : gradFun g f x = 0)
    (h : ∀ (v : V x) (a : ℝ), v ≠ 0 → Weight g x v a → |a| < 1) :
    Monotone (fun k : ℕ => divergenceG g (transverse g f k) x) := by
  obtain ⟨e,d,_,hd⟩ := weight_basis hk hb x
  intro k l hkl
  simp only [div_transverse hs hz hd]
  apply Finset.sum_le_sum
  intro i _
  apply sub_le_sub_left
  have hi := abs_lt.mp (h _ _ (e.ne_zero i) (hd i))
  exact pow_le_pow_of_le_one (by nlinarith [hi.1,hi.2])
    (sub_le_self _ (sq_nonneg _)) (by omega)

variable [CompactSpace M]

theorem transverse_uniform (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1)
    (h : ∀ x (v : V x) (a : ℝ), v ≠ 0 → Weight g x v a → |a| < 1)
    {a : ℝ} (hr : ∀ x ∈ criticalLevel g f a,
      r < (Rk : ℝ) - Module.finrank ℝ (weightSpace g x 0)) :
    ∃ k : ℕ, ∀ x ∈ criticalLevel g f a, r < divergenceG g (transverse g f k) x := by
  let U := fun k => {x | r < divergenceG g (transverse g f k) x}
  have ho (k : ℕ) : IsOpen (U k) :=
    isOpen_lt continuous_const (Local.divergence_g_contMDiff g (transverse g f k)).continuous
  have hu : criticalLevel g f a ⊆ ⋃ k, U k := by
    intro y hy
    obtain ⟨k,hk'⟩ := ((transverse_limit hk hb hs hy.1 (h y)).eventually
      (lt_mem_nhds (hr y hy))).exists
    exact mem_iUnion.mpr ⟨k,hk'⟩
  obtain ⟨S,hS⟩ := (criticalLevel_compact hk f a).elim_finite_subcover U ho hu
  refine ⟨S.sup id,fun x hx => ?_⟩
  obtain ⟨k,hkS,hk'⟩ := mem_iUnion₂.mp (hS hx)
  exact lt_of_lt_of_le hk' (transverse_mono hk hb hs hx.1 (h x)
    (show k ≤ S.sup id from Finset.le_sup (f := id) hkS))

end AncientKRF.Soliton.Newton
end
