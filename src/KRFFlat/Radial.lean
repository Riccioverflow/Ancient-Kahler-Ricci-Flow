import KRFFlat.Along

/-! # Radial transport inside an invariant distribution. -/
noncomputable section
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
namespace AncientKRF.Flat
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
variable {g : SmoothRiemannianMetric I M} {K : Subspaces I M}
variable [T2Space (TangentBundle I M)]
open DifferentialGeometry.Geometry.Exponential

theorem radial_value (inv : Invariant g K) (p : M) (v : TangentSpace I p)
    (X : SmoothField I M) (h0 : X p ∈ K p) {y : M}
    (hy : y ∈ (normalChartAt g p).source)
    (hn : ‖(2 : ℝ) • normalChartAt g p y‖ < Geodesic.radialRadius g p)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1,
      s • normalChartAt g p y ∈ (normalChartAt g p).target ∧
      ∀ᶠ z in 𝓝 ((normalChartAt g p).symm (s • normalChartAt g p y)),
        X z = radialTransportSection g p v z) :
    X y ∈ K y ∧ leviCivitaConnection g X y (euler (normalChartAt g p) y) = 0 := by
  let e := normalChartAt g p
  let u : E := (2:ℝ) • e y
  let γ : ℝ → M := fun t => expMap g p (show TangentSpace I p from t • u)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ γ t := by
    have c : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun s : ℝ => s • u) :=
      contMDiff_id.smul contMDiff_const
    have hb := Geodesic.norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p
      (v := (show TangentSpace I p from u)) hn (s := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (GaussLemma.expMap_contMDiffAt_infty_of_norm_lt_radius g p hb).comp t c.contMDiffAt
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) :
      t • u ∈ e.target ∧ ∀ᶠ z in 𝓝 (γ t), X z = radialTransportSection g p v z := by
    have eq : t • u = (t * 2) • e y := smul_smul t (2:ℝ) (e y)
    have a := ha (t*2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← eq] at a
    rw [normalChartAt_symm_apply g p a.1] at a
    exact a
  have der (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) :
      covDerivAlong g γ (fun s => X (γ s)) t = 0 := by
    have q := (hd t ht).continuousAt.eventually (he t ht).2
    rw [ParallelTransport.Construction.covDerivAlong_congr_of_eventuallyEq g γ (V := fun s => X (γ s))
      (W := fun s => radialTransportSection g p v (γ s)) q]
    exact radialTransportSection_covDerivAlong_center_zero g p
      (X := (show TangentSpace I p from u)) hn v t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have start : γ 0 = p := by
    unfold γ
    rw [zero_smul]
    exact expMap_zero g p
  have ini : X (γ 0) ∈ K (γ 0) := by rw [start]; exact h0
  obtain ⟨mem,d⟩ := parallel_segment inv X (by norm_num : (0:ℝ) < 1/2) hd der ini
  have endp : (1/2:ℝ) • u = e y := by unfold u; rw [smul_smul]; norm_num
  have tail : γ (1/2) = y := by
    unfold γ
    rw [endp]
    exact (normalChartAt_symm_apply g p (e.map_source hy)).symm.trans (e.left_inv hy)
  have last : (1/2:ℝ) ∈ Icc (0:ℝ) (1/2) := by norm_num
  have ray : ∀ᶠ s in 𝓝 (1/2:ℝ), e (γ s) = s • u := by
    have c : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
    filter_upwards [c.continuousAt.eventually (e.open_target.eventually_mem (he _ last).1)]
      with s hs
    exact normalChartAt_expMap_smul g p u s hs
  have el := euler_velocity (e := e) (γ := γ)
    (show γ (1/2) ∈ e.source from tail.symm ▸ hy)
    ((hd _ last).mdifferentiableAt (by simp)) ray
  have z : leviCivitaConnection g X (γ (1/2)) (euler e (γ (1/2))) = 0 := by
    rw [el, map_smul, d, smul_zero]
  rw [tail] at mem z
  exact ⟨mem,z⟩

end AncientKRF.Flat
