import KRFPropagation.Move
import DifferentialGeometry.Analysis.Calculus.Compactness.ArzelaAscoli
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Finite

/-! # Compactness for functions given on exhausting balls -/
noncomputable section
open Filter Set
open scoped Topology
namespace AncientKRF.Reduced
variable {X : Type*} [PseudoMetricSpace X]

/-- A finite number of early terms can depend on the center. -/
theorem equi_of_eventual (g : ℕ → C(X,ℝ))
    (h : ∀ x : X, ∀ ε > (0:ℝ), ∃ N : ℕ,
      ∀ᶠ y in 𝓝 x, ∀ n ≥ N, dist (g n x) (g n y) < ε) :
    Equicontinuous (fun i => (g i : X → ℝ)) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  obtain ⟨N,hN⟩ := h x ε hε
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ Iio N, dist (g i x) (g i y) < ε := by
    apply (eventually_all_finite (finite_Iio N)).mpr
    intro i _
    have hc : Continuous (fun y => dist (g i x) (g i y)) :=
      continuous_const.dist (g i).continuous
    exact (hc.tendsto x).eventually (Iio_mem_nhds (by simpa only [dist_self] using hε))
  filter_upwards [he,hN] with y hy hy'
  intro i
  rcases lt_or_ge i N with hi | hi
  · exact hy i hi
  · exact hy' i hi

theorem bounded_of_eventual {f : ℕ → ℝ} {B : ℝ} (h : ∀ᶠ i in atTop, f i ≤ B) :
    BddAbove (range f) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨C,hC⟩ := ((finite_Iio N).image f).bddAbove
  refine ⟨max B C,?_⟩
  rintro _ ⟨i,rfl⟩
  rcases lt_or_ge i N with hi | hi
  · exact le_max_of_le_right (hC ⟨i,hi,rfl⟩)
  · exact le_max_of_le_left (hN i hi)

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]

/-- The functions need neither global continuity nor any estimates off the
exhausting sets. The selected Tietze extensions agree with them on every
compact set from some index on. -/
theorem exhaust_ascoli (p : X) (f : ℕ → X → ℝ)
    (hc : ∀ r : ℝ, 0 ≤ r → ∀ᶠ i in atTop,
      ContinuousOn (f i) (Metric.closedBall p r))
    (hb : ∀ x : X, ∃ B : ℝ, ∀ᶠ i in atTop, |f i x| ≤ B)
    (he : ∀ r : ℝ, 0 < r → ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ i in atTop,
      ∀ x ∈ Metric.closedBall p r, ∀ y ∈ Metric.closedBall p r,
        dist x y < δ → dist (f i x) (f i y) < ε) :
    ∃ (ψ : ℕ → ℕ) (g : C(X,ℝ)), StrictMono ψ ∧
      ∀ A : Set X, IsCompact A → TendstoUniformlyOn (fun n => f (ψ n)) g atTop A := by
  classical
  choose N hN using fun n : ℕ => eventually_atTop.mp (hc n (Nat.cast_nonneg n))
  let u := fun n : ℕ => max n (N n)
  obtain ⟨ρ,hρ,hφ⟩ := strictMono_subseq_of_id_le (u := u) (fun _ => le_max_left _ _)
  let φ := u ∘ ρ
  have hφ' : StrictMono φ := hφ
  have hext (n : ℕ) : ∃ G : C(X,ℝ), ∀ x ∈ Metric.closedBall p (n:ℝ), G x = f (φ n) x := by
    have hn : ContinuousOn (f (φ n)) (Metric.closedBall p (n:ℝ)) :=
      (hN (ρ n) (φ n) (le_max_right _ _)).mono
        (Metric.closedBall_subset_closedBall (by exact_mod_cast hρ.id_le n))
    let q : C(Metric.closedBall p (n:ℝ),ℝ) :=
      ⟨_,continuousOn_iff_continuous_domRestrict.mp hn⟩
    obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq Metric.isClosed_closedBall q
    exact ⟨G,fun x hx => DFunLike.congr_fun hG ⟨x,hx⟩⟩
  choose G hG using hext
  have hB (x : X) : BddAbove (range fun n => |G n x|) := by
    obtain ⟨B,hx⟩ := hb x
    apply bounded_of_eventual (B := B)
    filter_upwards [hφ'.tendsto_atTop.eventually hx,
      (show Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (dist x p))]
      with n h1 h2
    rwa [hG n x h2]
  have hEq : Equicontinuous (fun n => (G n : X → ℝ)) := by
    apply equi_of_eventual
    intro x ε hε
    let r := dist x p + 1
    have hr : 0 < r := add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one
    have hxr : dist x p < r := lt_add_one _
    obtain ⟨δ,hδ,hgood⟩ := he r hr ε hε
    have hlarge : ∀ᶠ n : ℕ in atTop, r ≤ (n:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)
    obtain ⟨m,hm⟩ := eventually_atTop.mp (hlarge.and (hφ'.tendsto_atTop.eventually hgood))
    refine ⟨m,?_⟩
    filter_upwards [Metric.ball_mem_nhds x hδ,Metric.isOpen_ball.mem_nhds
      (show x ∈ Metric.ball p r from hxr)] with y hy hy'
    intro n hn
    obtain ⟨h1,h2⟩ := hm n hn
    have hsub : Metric.closedBall p r ⊆ Metric.closedBall p (n:ℝ) :=
      Metric.closedBall_subset_closedBall h1
    have hyn : y ∈ Metric.closedBall p r := Metric.ball_subset_closedBall hy'
    rw [hG n x (hsub hxr.le),hG n y (hsub hyn)]
    exact h2 x hxr.le y hyn (by rw [dist_comm]; exact hy)
  obtain ⟨σ,g,hσ,hlim⟩ :=
    DifferentialGeometry.Analysis.Calculus.Compactness.arzelaAscoli_subseq_tendstoUniformlyOnCompacts
      G hEq hB
  refine ⟨φ ∘ σ,g,hφ'.comp hσ,fun A hA => ?_⟩
  obtain ⟨R,hR⟩ := hA.isBounded.subset_closedBall p
  have hevent : ∀ᶠ n in atTop, R ≤ (σ n : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop R)
  apply (hlim A hA).congr
  filter_upwards [hevent] with n hn
  exact fun x hx => hG _ x (Metric.closedBall_subset_closedBall hn (hR hx))

end AncientKRF.Reduced
