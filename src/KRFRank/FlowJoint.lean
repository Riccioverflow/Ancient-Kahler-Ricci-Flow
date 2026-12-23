import KRFRank.FieldFlow

/-! # Joint derivative of a flow in space and in one real time coordinate -/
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
local notation "I₀" => ModelWithCorners.prod Iᵣ I
local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "I₇" => ModelWithCorners.prod I I₂

theorem fieldFlow_joint (X : SmoothField I M) (t r : ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv I₀ I (fun z : ℝ × M => fieldFlow X z.1 z.2) (t,x) (r,v) =
      r • X (fieldFlow X t x) + mfderiv I I (fieldFlow X t) x v := by
  let f := fun z : ℝ × M => fieldFlow X z.1 z.2
  let A : ℝ × E →L[ℝ] E := mfderiv I₀ I f (t,x)
  have hd : MDifferentiable I₀ I f := (fieldFlow_regular X).mdifferentiable (by decide)
  have ht : A (1,0) = X (fieldFlow X t x) := by
    have hb : MDifferentiable Iᵣ I₀ (fun s : ℝ => (id s,x)) :=
      mdifferentiable_id.prodMk mdifferentiable_const
    have he := mfderiv_comp_apply t (hd _) (hb t) (1 : ℝ)
    rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const] at he
    exact he.symm.trans (fieldFlow_velocity X t x)
  have hx : A (0,v) = mfderiv I I (fieldFlow X t) x v := by
    have hb : MDifferentiable I I₀ (fun y : M => (t,id y)) :=
      mdifferentiable_const.prodMk mdifferentiable_id
    have he := mfderiv_comp_apply x (hd _) (hb x) v
    rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id,mfderiv_id,mfderiv_const] at he
    exact he.symm
  change A (r,v) = _
  rw [show ((r,v) : ℝ × E) = r • (1,0) + (0,v) by simp,map_add,map_smul,ht,hx]

def axisFlow (X : SmoothField I M) (L : ℂ →L[ℝ] ℝ) (q : M × ℂ) :=
  fieldFlow X (L q.2) q.1

theorem axisFlow_regular (X : SmoothField I M) (L : ℂ →L[ℝ] ℝ) :
    ContMDiff I₇ I ∞ (axisFlow X L) :=
  (fieldFlow_regular X).comp ((L.contDiff.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)

theorem axisFlow_derivative (X : SmoothField I M) (L : ℂ →L[ℝ] ℝ) (q : M × ℂ)
    (v : TangentSpace I q.1) (w : ℂ) :
    mfderiv I₇ I (axisFlow X L) q (v,w) =
      L w • X (fieldFlow X (L q.2) q.1) + mfderiv I I (fieldFlow X (L q.2)) q.1 v := by
  let j := fun z : M × ℂ => ((L ∘ Prod.snd) z,z.1)
  have df : MDifferentiableAt I₇ I Prod.fst q := mdifferentiableAt_fst
  have ds : MDifferentiableAt I₇ I₂ Prod.snd q := mdifferentiableAt_snd
  have dl := L.differentiableAt.mdifferentiableAt (x := q.2)
  have dj : MDifferentiableAt I₇ I₀ j q := (dl.comp q ds).prodMk df
  have he : mfderiv I₇ I₀ j q (v,w) = (L w,v) := by
    unfold j
    rw [mfderiv_prodMk (dl.comp q ds) df,mfderiv_fst,mfderiv_comp q dl ds,mfderiv_snd,
      mfderiv_eq_fderiv,L.fderiv]
    rfl
  change mfderiv I₇ I ((fun z : ℝ × M => fieldFlow X z.1 z.2) ∘ j) q (v,w) = _
  rw [mfderiv_comp_apply q ((fieldFlow_regular X).mdifferentiableAt (by decide)) dj,he]
  exact fieldFlow_joint X (L q.2) (L w) q.1 v


end AncientKRF.Sphere.Dolbeault
end
