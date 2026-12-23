import KRFSpacetime.Window
import KRFPropagation.Variation
import DifferentialGeometry.Topology.UniformConvergence.LocallyUniformConvergence

/-! # Removing the regular-pole restriction

The pointwise convergence from H03 is combined with a joint modulus on
the fixed reference scale T. This argument never assumes nonnegative
curvature operator.
-/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 1400000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b T : ℝ}
  [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

open Harnack.Height

/-- The pole approaches b from the left, while time and position vary freely. -/
theorem length_joint_left (h : F.KappaSolution J κ) (hi : F.IsTypeI) (p x : M)
    (hb : b ≤ 0) (ht : 0 < T)
    {α : Type*} {l : Filter α} {a r : α → ℝ} {y : α → M}
    (ha : Tendsto a l (𝓝[≤] b)) (hr : Tendsto r l (𝓝 T)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => redLength F.S (a i) p (y i) (r i)) l
      (𝓝 (redLength F.S b p x T)) := by
  obtain ⟨K,_,k⟩ := Propagation.cap_of_decay hi
  have hfix : Tendsto (fun i => redLength F.S (a i) p x T) l
      (𝓝 (redLength F.S b p x T)) :=
    ((lcost_pole_continuity h hb ht p x).div_const (2*Real.sqrt T)).tendsto.comp ha
  have hb' : b-T < 0 := sub_neg.mpr (hb.trans_lt ht)
  have htime := (ha.mono_right nhdsWithin_le_nhds).sub_const T
  have hrad (o : M) {z : α → M} (hz : Tendsto z l (𝓝 x)) :
      Tendsto (fun i => (riemannianEDistOf (slice F (a i) ht) o (z i)).toReal) l
        (𝓝 ((riemannianEDistOf (slice F b ht) o x).toReal)) := by
    simp only [slice_radius]
    exact ((Propagation.radius_cont F o x hb').tendsto.comp
      (htime.prodMk_nhds hz)).div_const _
  have hx := hrad x hy
  rw [riemannianEDistOf_self,ENNReal.toReal_zero] at hx
  have hratio : Tendsto (fun i => r i / T) l (𝓝 1) := by
    simpa only [div_self ht.ne'] using hr.div_const T
  let R := (riemannianEDistOf (slice F b ht) p x).toReal + 1
  have hR : (riemannianEDistOf (slice F b ht) p x).toReal < R := lt_add_one _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,hm⟩ := joint_modulus h k R (half_pos hε)
  filter_upwards [ha.eventually self_mem_nhdsWithin,
    (hrad p hy).eventually (Iio_mem_nhds hR),
    (hrad p (z := fun _ => x) tendsto_const_nhds).eventually (Iio_mem_nhds hR),
    hx.eventually (Iio_mem_nhds hd),
    hratio.eventually (Icc_mem_nhds (by norm_num : (1/2:ℝ) < 1) (by norm_num : (1:ℝ) < 2)),
    Metric.tendsto_nhds.mp hratio d hd,Metric.tendsto_nhds.mp hfix _ (half_pos hε)]
      with i hi hip hiq hix hit hid hie
  rw [Real.dist_eq,abs_sub_comm] at hid
  have hu := hm _ ((show a i ≤ b from hi).trans hb) T ht p x (y i) 1 (by norm_num)
    _ hit (le_of_lt hiq) (le_of_lt hip) hid.le (le_of_lt hix)
  rw [mul_one, mul_div_cancel₀ _ ht.ne',dist_comm] at hu
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hu hie).trans_eq (add_halves ε))

theorem length_continuous (h : F.KappaSolution J κ) (hi : F.IsTypeI) (p : M) (hb : b ≤ 0) :
    ContinuousOn (fun z : ℝ × M => redLength F.S b p z.2 z.1) (Ioi 0 ×ˢ univ) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  exact length_joint_left h hi p z.2 hb hz.1
    (tendsto_const_nhdsWithin (mem_Iic.mpr le_rfl)) continuousAt_fst.tendsto
      continuousAt_snd.tendsto

theorem pole_locally_uniform (h : F.KappaSolution J κ) (hi : F.IsTypeI) (p : M) (hb : b ≤ 0) :
    TendstoLocallyUniformlyOn (fun a (z : ℝ × M) => redLength F.S a p z.2 z.1)
      (fun z => redLength F.S b p z.2 z.1) (𝓝[≤] b) (Ioi 0 ×ˢ univ) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hv : Tendsto (fun w : ℝ × (ℝ × M) => w.2)
      ((𝓝[≤] b) ×ˢ 𝓝[Ioi 0 ×ˢ univ] z) (𝓝 z) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hu := length_joint_left h hi p z.2 hb hz.1
    (a := fun w : ℝ × (ℝ × M) => w.1) tendsto_fst hv.fst_nhds hv.snd_nhds
  have hw := (length_continuous h hi p hb z hz).tendsto.comp
    (show Tendsto (fun w : ℝ × (ℝ × M) => w.2) ((𝓝[≤] b) ×ˢ 𝓝[Ioi 0 ×ˢ univ] z)
      (𝓝[Ioi 0 ×ˢ univ] z) from tendsto_snd)
  exact (hw.prodMk_nhds hu).mono_right (nhds_le_uniformity _)

end AncientKRF.Reduced
end
