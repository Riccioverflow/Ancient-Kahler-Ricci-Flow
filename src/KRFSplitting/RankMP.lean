import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.SystemSource

/-! # The noncompact rank principle for an eternal positive heat supersolution

Only the value of the source at the given solution is needed. At each
spacetime point we use that value as a constant function of the comparison
endomorphism. Its Lipschitz constant in this argument is zero.
-/
noncomputable section
open Bundle Set CovariantDerivative Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open PositiveSystem

namespace AncientKRF.RankMP

set_option maxHeartbeats 1100000

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

variable [I.Boundaryless] [ConnectedSpace M]

structure PositiveHeat (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    (A : ℝ → ∀ x, V x →L[ℝ] V x) : Prop where
  metric : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
  regular : ∀ t, ContMDiffCovariantDerivative (cov t) ∞
  compatible : ∀ t, (cov t).IsMetricCompatible
  positive : ∀ t x, (A t x).IsPositive
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun p : ℝ × M => (TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x)))
  evolution : ∀ t x, ∃ B : V x →L[ℝ] V x, (∀ v, 0 ≤ ⟪B v,v⟫) ∧
    HasDerivAt (fun r => A r x)
      (rawBundleEndomorphismConnLap (g t) (cov t) (A t) x + B) t

variable {g : ℝ → SmoothRiemannianMetric I M} {cov : ℝ → CovariantDerivative I F V}
    {A : ℝ → ∀ x, V x →L[ℝ] V x}

theorem PositiveHeat.interval (h : PositiveHeat g cov A) {T : ℝ} (hT : 0 < T) :
    (∀ t ∈ Ioo 0 T, ∀ x y,
      Module.finrank ℝ (A t x).range = Module.finrank ℝ (A t y).range) ∧
    (∀ x, MonotoneOn (fun t => Module.finrank ℝ (A t x).range) (Ioo 0 T)) ∧
    (∀ t ∈ Ioo 0 T, ∀ x, ∃ ε ∈ Ioc 0 t, ∀ s ∈ Ioc (t - ε) t,
      Module.finrank ℝ (A s x).range = Module.finrank ℝ (A t x).range) := by
  classical
  let a : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯ :=
    fun t => ⟨A t, h.smooth.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)⟩
  choose B hB hd using h.evolution
  let R := fun t (x : M) (_ : V x →L[ℝ] V x) => B t x
  let X := fun (_ : ℝ) (x : M) => (0 : TangentSpace I x)
  have hx : Continuous (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M)) :=
    (contMDiff_zeroSection (IB := I) (F := E) (n := ∞) ℝ (TangentSpace I : M → Type _)).continuous.comp continuous_snd
  have hn (t : ℝ) (_ : t ∈ Ioo 0 T) (x : M) : satisfiesNullEigenvectorCondition (R t x) :=
    fun _ _ v _ => hB t x v
  have r := finrank_range_spatially_constant_and_locally_constant_of_contMDiffOn
    (I := I) g cov hT h.metric.contMDiffOn (fun t _ => h.regular t)
    (fun t _ => h.compatible t) a (fun t _ => h.positive t)
    h.smooth.continuous.continuousOn X hx.continuousOn R hn
    (by
      intro s t _ _ _ K _ r _
      refine ⟨0, le_rfl, ?_⟩
      intro q _ z _ D E _ _ _ _
      simp [R])
    (by
      intro q _ z
      dsimp only [X, R]
      rw [map_zero, add_zero]
      exact hd q z)
  exact ⟨r.1, r.2.1, r.2.2.1⟩


omit [I.Boundaryless] [ConnectedSpace M] in
theorem PositiveHeat.translate (h : PositiveHeat g cov A) (a : ℝ) :
    PositiveHeat (fun t => g (t+a)) (fun t => cov (t+a)) (fun t => A (t+a)) := by
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (p.1 + a, p.2)) :=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  refine ⟨h.metric.comp hp, fun t => h.regular _, fun t => h.compatible _,
    fun t => h.positive _, h.smooth.comp hp, ?_⟩
  intro t x
  obtain ⟨B,hb,hd⟩ := h.evolution (t+a) x
  exact ⟨B,hb,hd.comp_add_const t a⟩

theorem PositiveHeat.rank_le (h : PositiveHeat g cov A) {s t : ℝ}
    (hst : s ≤ t) (x y : M) :
    Module.finrank ℝ (A s x).range ≤ Module.finrank ℝ (A t y).range := by
  let a := s - 1
  let T := t - a + 1
  have h1 : s - a ∈ Ioo 0 T := by unfold T a; constructor <;> linarith
  have h2 : t - a ∈ Ioo 0 T := by unfold T a; constructor <;> linarith
  obtain ⟨sp,m,_⟩ := (h.translate a).interval (h1.1.trans h1.2)
  have k := (m x h1 h2 (by linarith)).trans_eq (sp _ h2 x y)
  change Module.finrank ℝ (A (s - a + a) x).range ≤ Module.finrank ℝ (A (t - a + a) y).range at k
  rw [sub_add_cancel, sub_add_cancel] at k
  exact k

theorem PositiveHeat.left_interval (h : PositiveHeat g cov A) (t : ℝ) :
    ∃ a < t, ∀ s ∈ Ioc a t, ∀ x y,
      Module.finrank ℝ (A s x).range = Module.finrank ℝ (A t y).range := by
  obtain ⟨z⟩ := (inferInstance : Nonempty M)
  obtain ⟨ε,hε,he⟩ := ((h.translate (t-1)).interval
    (show (0:ℝ) < 2 by norm_num)).2.2 1 (by constructor <;> norm_num) z
  refine ⟨t-ε, sub_lt_self _ hε.1, ?_⟩
  intro s hs x y
  have eq := he (s-(t-1)) (by constructor <;> linarith [hs.1,hs.2])
  rw [sub_add_cancel, show 1 + (t - 1) = t by ring] at eq
  exact le_antisymm (h.rank_le hs.2 x y)
    ((h.rank_le le_rfl y z).trans ((le_of_eq eq.symm).trans (h.rank_le le_rfl z x)))

end AncientKRF.RankMP
