import KRFSphere.EquationSmooth

/-! # Smooth convergence of the induced equations -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

open Complex
variable {p : ℂ →L[ℝ] F} {K : Operator F} {J : StructureMap F}

open DifferentialGeometry.Analysis.Calculus.MapConvergence
variable [FiniteDimensional ℝ F] {S : ℕ → StructureMap F}

theorem evaluate_convergence
    {D E P Q Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set D} {V : Set E}
    (hu : IsOpen U) (hv : IsOpen V) {b : D → E} {p : D → P}
    {s : ℕ → E → Q} {s₀ : E → Q} {eval : P × Q → Y}
    (hb : ContDiffOn ℝ ∞ b U) (hp : ContDiffOn ℝ ∞ p U)
    (hm : MapsTo b U V) (h : MapCInfConvergenceOnCompacts V s s₀)
    (hs : ∀ i, ContDiffOn ℝ ∞ (s i) V) (hs₀ : ContDiffOn ℝ ∞ s₀ V)
    (he : ContDiff ℝ ∞ eval) :
    MapCInfConvergenceOnCompacts U (fun i a => eval (p a,s i (b a)))
      (fun a => eval (p a,s₀ (b a))) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ _
  have ht := MapCInfConvergenceOnCompacts.precomp hu hv h hb hm hs hs₀
  have hc (i) : ContDiffOn ℝ ∞ (fun a => s i (b a)) U := (hs i).comp hb hm
  have hc₀ : ContDiffOn ℝ ∞ (fun a => s₀ (b a)) U := hs₀.comp hb hm
  have hq : MapCInfConvergenceOnCompacts U
      (fun i a => (p a,s i (b a))) (fun a => (p a,s₀ (b a))) := by
    intro L hl hL r
    exact MapCPConvergenceOn.prodMk hu hL (mapCInfConvergence_const p L hl hL r)
      (ht L hl hL r) (fun _ => hp) hp hc hc₀
  exact MapCInfConvergenceOnCompacts.comp_of_finiteDimensional hu isOpen_univ hq
    (mapCInfConvergence_const eval) (fun i => hp.prodMk (hc i))
    (hp.prodMk hc₀) (fun _ => he.contDiffOn) he.contDiffOn
    (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)

theorem equation_convergence_aux (h : MapCInfConvergenceOnCompacts (tube F)
      S (fun _ => standard)) (hs : ∀ i, ContDiffOn ℝ ∞ (S i) (tube F)) :
    MapCInfConvergenceOnCompacts (jetTube F)
      (fun i => equation (S i)) (fun _ => 0) := by
  have ht := evaluate_convergence (D := ℂ × Jet F) (E := Space F)
    (P := ℂ →L[ℝ] F) (Q := Operator F) (Y := F)
    (b := base) (p := derivPart) (eval := evaluate)
    open_jetTube open_tube base_smooth.contDiffOn part_smooth.contDiffOn
    maps_base h hs contDiffOn_const smooth_evaluate
  rw [← equation_zero (F := F)]
  exact ht

theorem equation_convergence (h : MapCInfConvergenceOnCompacts (tube F)
      S (fun _ => standard)) (hs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (S i) (tube F)) :
    MapCInfConvergenceOnCompacts (jetTube F)
      (fun i => equation (S i)) (fun _ => 0) := by
  classical
  let R (i : ℕ) : StructureMap F :=
    if ContDiffOn ℝ ∞ (S i) (tube F) then S i else fun _ => standard
  have he : ∀ᶠ i in atTop, R i = S i := hs.mono (fun i hi => ite_eq_left hi)
  have ht : MapCInfConvergenceOnCompacts (tube F) R (fun _ => standard) :=
    h.congr_eventually open_tube (he.mono (fun _ hi x _ => congrFun hi x)) (Set.eqOn_refl _ _)
  have hr (i) : ContDiffOn ℝ ∞ (R i) (tube F) := by
    unfold R
    split
    · assumption
    exact contDiffOn_const
  apply (equation_convergence_aux ht hr).congr_eventually open_jetTube _ (Set.eqOn_refl _ _)
  filter_upwards [he] with i hi
  rw [hi]
  exact Set.eqOn_refl _ _

end AncientKRF.Sphere.Dolbeault
end
