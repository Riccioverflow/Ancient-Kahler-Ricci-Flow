import KRFRank.Common
import KRFRank.NoPlane

/-! # A fixed Cartesian plane from a single null direction at any time -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.TimeInterval
namespace AncientKRF
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {J : TangentJ I M} {κ : ℝ}
variable [SigmaCompactSpace M] [SimplyConnectedSpace M]
  [NeZero (Module.finrank ℝ E)]


variable {F : AncientFlow I M}

open Product

theorem AncientFlow.KappaSolution.common_pair (h : F.KappaSolution J κ)
    {t : ℝ} (ht : t ≤ 0) {x : M} {v : TangentSpace I x}
    (hv : v ≠ 0) (hz : ricciTensor (F.S.metric t) x v v = 0) :
    ∃ X Y : SmoothField I M, CommonUnit F.pastFamily.metric X ∧ CommonUnit F.pastFamily.metric Y ∧
      (∀ x, Y x = J x (X x)) ∧ ∀ t x, (F.pastFamily.metric t).inner x (X x) (Y x) = 0 := by
  have d := h.common_kernel
  have K (s : ℝ) : IsKahler (F.pastFamily.metric s) J := h.kahler _ (min_le_right s 0)
  have mem : v ∈ (ricciSharp (F.pastFamily.metric 0) x).ker := by
    rw [d.fixed 0 t x,F.past_metric ht,(h.kahler t ht).sharp_null_iff x (h.bk t ht x)]
    exact hz
  let a := (F.pastFamily.metric 0).inner x v v
  have ha : 0 < a := (F.pastFamily.metric 0).pos x v hv
  let w := (Real.sqrt a)⁻¹ • v
  have hw : (F.pastFamily.metric 0).inner x w w = 1 := by
    unfold w
    rw [map_smul, map_smul, smul_apply]
    change (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * a) = 1
    rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
  have mw : w ∈ (ricciSharp (F.pastFamily.metric 0) x).ker := Submodule.smul_mem _ _ mem
  obtain ⟨X,ex,hX⟩ := (d.fields 0 x w).mp mw
  have pa : ParallelOn (F.pastFamily.metric 0) univ X :=
    ⟨fun y _ => X.contMDiff y,fun y _ => hX 0 y⟩
  have unit (y : M) : (F.pastFamily.metric 0).inner y (X y) (X y) = 1 := by
    rw [pa.inner_eq pa isOpen_univ isPreconnected_univ (mem_univ y) (mem_univ x),ex,hw]
  let Y := (K 0).rotate X
  have hY (s : ℝ) : ParallelField (F.pastFamily.metric s) Y := (K s).rotate_parallel (hX s)
  have fixed (Z : SmoothField I M) (z : ∀ s, ParallelField (F.pastFamily.metric s) Z)
      (s : ℝ) (y : M) := h.fixed_pairing s y (Z y) ((d.fields 0 y (Z y)).mpr ⟨Z,rfl,z⟩)
  refine ⟨X,Y,⟨unit,hX,fixed X hX⟩,
    ⟨fun y => ((K 0).orthogonal y _ _).trans (unit y),hY,fixed Y hY⟩,fun _ => rfl,?_⟩
  intro s y
  have orth := (K s).orthogonal y (X y) (J y (X y))
  rw [(K s).square, map_neg, (F.pastFamily.metric s).symm y (J y (X y)) (X y)] at orth
  change (F.pastFamily.metric s).inner y (X y) (J y (X y)) = 0
  linarith

end AncientKRF

namespace AncientKRF
open Product

theorem AncientFlow.KappaSolution.split_plane
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [SimplyConnectedSpace M] {F : AncientFlow 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {κ : ℝ}
    (h : F.KappaSolution J κ) {t : ℝ} (ht : t ≤ 0) {x : M} {v : TangentSpace 𝓘(ℝ,E) x}
    (hv : v ≠ 0) (hz : ricciTensor (F.S.metric t) x v v = 0) :
    ∃ d : ℕ, Module.finrank ℝ E = d + 2 ∧ Nonempty (PlaneSplit F.pastFamily.metric J d) := by
  let : Nontrivial E := ⟨v,0,hv⟩
  let : NeZero (Module.finrank ℝ E) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨X,Y,hX,hY,hr,ho⟩ := h.common_pair ht hv hz
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := E)).ne'
  obtain ⟨S⟩ := split_line hX (fun s => F.complete _ (min_le_right s 0)) hm
  obtain ⟨d,hd,h⟩ := split_pair (J := J) S hY hr (ho 0)
  exact ⟨d,by omega,h⟩

end AncientKRF
end
