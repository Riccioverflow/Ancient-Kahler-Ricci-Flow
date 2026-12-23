import KRFSplitting.FormRank

/-! # Spatial Ricci rank up to a final time, without evolution past the endpoint -/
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

structure PastHeat (g : ℝ → SmoothRiemannianMetric I M)
    (cov : ℝ → CovariantDerivative I F V)
    (A : ℝ → ∀ x, V x →L[ℝ] V x) : Prop where
  metric : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (Iic 0 ×ˢ univ)
  regular : ∀ t, ContMDiffCovariantDerivative (cov t) ∞
  compatible : ∀ t ≤ 0, (cov t).IsMetricCompatible
  positive : ∀ t ≤ 0, ∀ x, (A t x).IsPositive
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun p : ℝ × M => (TotalSpace.mk' (F →L[ℝ] F) p.2 (A p.1 p.2) :
        TotalSpace (F →L[ℝ] F) (fun x => V x →L[ℝ] V x))) (Iic 0 ×ˢ univ)
  slice : ∀ t, ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x => TotalSpace.mk' (F →L[ℝ] F) x (A t x))
  evolution : ∀ t < 0, ∀ x, ∃ B : V x →L[ℝ] V x, (∀ v, 0 ≤ ⟪B v,v⟫) ∧
    HasDerivAt (fun r => A r x)
      (rawBundleEndomorphismConnLap (g t) (cov t) (A t) x + B) t

variable {g : ℝ → SmoothRiemannianMetric I M} {cov : ℝ → CovariantDerivative I F V}
    {A : ℝ → ∀ x, V x →L[ℝ] V x}

theorem PastHeat.rank_le (h : PastHeat g cov A) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0)
    (x y : M) : Module.finrank ℝ (A s x).range ≤ Module.finrank ℝ (A t y).range := by
  classical
  let a := s - 1
  let T := -a
  have hT : 0 < T := by unfold T a; linarith
  have h1 : s - a ∈ Ioc 0 T := by unfold T a; constructor <;> linarith
  have h2 : t - a ∈ Ioc 0 T := by unfold T a; constructor <;> linarith
  have hshift {q : ℝ} (hq : q ∈ Icc 0 T) : q + a ≤ 0 := by
    have hq' : q ≤ -a := hq.2
    linarith
  have hevol (q : ℝ) (z : M) : ∃ B : V z →L[ℝ] V z, (∀ v, 0 ≤ ⟪B v,v⟫) ∧
      (q ∈ Ioo 0 T → HasDerivAt (fun r => A (r+a) z)
        (rawBundleEndomorphismConnLap (g (q+a)) (cov (q+a)) (A (q+a)) z + B) q) := by
    by_cases hq : q ∈ Ioo 0 T
    · have hs : q + a < 0 := by have hq' : q < -a := hq.2; linarith
      obtain ⟨B,hb,hd⟩ := h.evolution _ hs z
      exact ⟨B,hb,fun _ => hd.comp_add_const q a⟩
    · exact ⟨0,fun v => by simp,fun h => (hq h).elim⟩
  choose B hB hd using hevol
  let L : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯ :=
    fun q => ⟨A (q+a),h.slice _⟩
  let R := fun q (z : M) (_ : V z →L[ℝ] V z) => B q z
  let X := fun (_ : ℝ) (z : M) => (0 : TangentSpace I z)
  have hx : Continuous (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M)) :=
    (contMDiff_zeroSection (IB := I) (F := E) (n := ∞) ℝ (TangentSpace I : M → Type _)).continuous.comp continuous_snd
  have hn (q : ℝ) (_ : q ∈ Ioo 0 T) (z : M) : satisfiesNullEigenvectorCondition (R q z) :=
    fun _ _ v _ => hB q z v
  let f (p : ℝ × M) := (p.1 + a,p.2)
  have hf : ContMDiff (𝓘(ℝ,ℝ).prod I) (𝓘(ℝ,ℝ).prod I) ∞ f :=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  have hm : MapsTo f (Icc 0 T ×ˢ univ) (Iic 0 ×ˢ univ) := fun p hp => ⟨hshift hp.1,hp.2⟩
  have r := finrank_range_spatially_constant_and_locally_constant_of_contMDiffOn_on_Icc
    (I := I) (fun q => g (q+a)) (fun q => cov (q+a)) hT
    (h.metric.comp hf.contMDiffOn hm) (fun _ _ => h.regular _)
    (fun _ hq => h.compatible _ (hshift (Ioo_subset_Icc_self hq))) L
    (fun _ hq => h.positive _ (hshift hq)) (h.smooth.comp hf.contMDiffOn hm).continuousOn
    X hx.continuousOn R hn
    (by
      intro s t _ _ _ K _ r _
      refine ⟨0,le_rfl,?_⟩
      intro q _ z _ D E _ _ _ _
      simp [R])
    (by
      intro q hq z
      dsimp only [X,R]
      rw [map_zero,add_zero]
      exact hd q z hq)
  have k := (r.2.1 x h1 h2 (by linarith)).trans_eq (r.1 _ h2 x y)
  change Module.finrank ℝ (A (s - a + a) x).range ≤ Module.finrank ℝ (A (t - a + a) y).range at k
  rw [sub_add_cancel,sub_add_cancel] at k
  exact k

theorem PastHeat.parallel_kernel (h : PastHeat g cov A) {t : ℝ} (ht : t < 0) :
    ∃ K : ContMDiffVectorSubbundle (I := I) (F := F) (V := V) (n := ∞),
      (∀ x, K.fiber x = (A t x).ker) ∧
      IsCovariantlyInvariantSubmoduleFamily (cov t) K.fiber ∧
      (cov t).IsParallelSet {p : TotalSpace F V | p.2 ∈ K.fiber p.1} := by
  classical
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let a : ℝ → Cₛ^∞⟮I; F →L[ℝ] F, (fun z : M ↦ V z →L[ℝ] V z)⟯ :=
    fun s => ⟨A s, h.slice s⟩
  let _ : ∀ z, FiniteDimensional ℝ (V z) := fun z => VectorBundle.finiteDimensional ℝ F V z
  let k := Module.finrank ℝ F - Module.finrank ℝ (A t p).range
  have hker (x : M) : Module.finrank ℝ (A t x).ker = k := by
    have hd := VectorBundle.finrank_eq ℝ F V x
    have hr := le_antisymm (h.rank_le (le_refl t) ht.le x p) (h.rank_le (le_refl t) ht.le p x)
    have hsum := (A t x).toLinearMap.finrank_range_add_finrank_ker
    unfold k
    omega
  let _ := h.regular t
  choose B hb hd using h.evolution t ht
  obtain ⟨K,_,hf,hi,hp,_⟩ := exists_parallel_kernel_at_right_endpoint_of_constant_rank
    (g t) (cov t) (h.compatible t ht.le) a (sub_lt_self t zero_lt_one)
    (fun s hs => h.positive s (hs.2.trans ht.le)) (fun _ => 0) B (fun x v _ => hb x v)
    (by
      intro x
      rw [map_zero, add_zero]
      exact (hd x).hasDerivWithinAt) k hker
  exact ⟨K,hf,hi,hp⟩

end AncientKRF.RankMP
