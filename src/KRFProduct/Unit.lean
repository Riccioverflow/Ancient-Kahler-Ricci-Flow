import KRFProduct.Line

/-! # A global complex line in the null directions when Ricci is not positive. -/
open Bundle Manifold Set CovariantDerivative
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
namespace AncientKRF
set_option maxHeartbeats 1200000
universe u

attribute [local instance] PeakFlow.topology PeakFlow.charted PeakFlow.smooth PeakFlow.t2
  PeakFlow.sigmaCompact PeakFlow.simply

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {κ : ℝ}

open Product

def PositiveRicci (P : PeakFlow.{u} I κ) : Prop :=
  ∀ t (x : P.M) (v : TangentSpace I x), v ≠ 0 → 0 < ricciTensor (P.S.metric t) x v v

variable [NeZero (Module.finrank ℝ E)]

theorem PeakFlow.pair (P : PeakFlow.{u} I κ) (hn : ¬ PositiveRicci P) :
    ∃ X Y : SmoothField I P.M, CommonUnit P.S.metric X ∧ CommonUnit P.S.metric Y ∧
      (∀ x, Y x = P.J x (X x)) ∧ ∀ t x, (P.S.metric t).inner x (X x) (Y x) = 0 := by
  have d := P.fixed_directions
  unfold PositiveRicci at hn
  push Not at hn
  obtain ⟨t,x,v,hv,neg⟩ := hn
  have mem : v ∈ (ricciSharp (P.S.metric 0) x).ker :=
    Classical.byContradiction fun n => neg.not_gt (d.positive_off_kernel t x v n)
  let a := (P.S.metric 0).inner x v v
  have ha : 0 < a := (P.S.metric 0).pos x v hv
  let w := (Real.sqrt a)⁻¹ • v
  have hw : (P.S.metric 0).inner x w w = 1 := by
    unfold w
    rw [map_smul, map_smul, smul_apply]
    change (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * a) = 1
    rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
  have mw : w ∈ (ricciSharp (P.S.metric 0) x).ker := Submodule.smul_mem _ _ mem
  obtain ⟨X,ex,hX⟩ := (d.common.fields 0 x w).mp mw
  have pa : ParallelOn (P.S.metric 0) univ X :=
    ⟨fun y _ => X.contMDiff y,fun y _ => hX 0 y⟩
  have unit (y : P.M) : (P.S.metric 0).inner y (X y) (X y) = 1 := by
    rw [pa.inner_eq pa isOpen_univ isPreconnected_univ (mem_univ y) (mem_univ x),ex,hw]
  let K := P.solution.kahler
  let Y := (K 0).rotate X
  have hY (s : ℝ) : ParallelField (P.S.metric s) Y := (K s).rotate_parallel (hX s)
  have fixed (Z : SmoothField I P.M) (z : ∀ s, ParallelField (P.S.metric s) Z)
      (s : ℝ) (y : P.M) := d.fixed_pairing s y (Z y) ((d.common.fields 0 y (Z y)).mpr ⟨Z,rfl,z⟩)
  refine ⟨X,Y,⟨unit,hX,fixed X hX⟩,
    ⟨fun y => ((K 0).orthogonal y _ _).trans (unit y),hY,fixed Y hY⟩,fun _ => rfl,?_⟩
  intro s y
  have orth := (K s).orthogonal y (X y) (P.J y (X y))
  rw [(K s).square, map_neg, (P.S.metric s).symm y (P.J y (X y)) (X y)] at orth
  change (P.S.metric s).inner y (X y) (P.J y (X y)) = 0
  linarith

end
end AncientKRF
