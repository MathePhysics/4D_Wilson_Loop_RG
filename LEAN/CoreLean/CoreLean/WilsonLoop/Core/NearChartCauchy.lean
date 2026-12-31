module

public import CoreLean.WilsonLoop.Core.BoundaryMoveFn
public import CoreLean.WilsonLoop.Core.NearPairExpansion
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.MixedCauchyEstimates

/-!
# Cauchy's estimate in the chart of the pairs near the trivial one

Supplement (`BALABAN_SUPPLEMENT.tex`), the proof of `lem:cell-identity`(i): a term which is
holomorphic and bounded at the pairs `(e^{iaA}, J)` of a small size has a small mixed second
derivative at the trivial pair. The proof reads two properties of the term only, holomorphy along
the families of a set of pairs and the bound on this set. So it holds for the terms of both kinds:
the regular terms (Core `def:regular-terms`) and the terms of the second family (Core
`def:derived-terms`), with the pairs over the trivial gauge field.

* `toNearForms_mem_interior`: a point of the chart of a size less than `ρ₀` is interior to the set
  of the points whose pairs lie in a set which contains the pairs of the size `ρ₀`.
* `PairOn.HolomorphicAlong.analyticOnNhd_nearChart`: such a function is analytic in the chart.
* `PairOn.HolomorphicAlong.norm_secondForm_nearChart_le`: the mixed Cauchy estimate.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Blocks

variable {N : ℕ} {G : GaugeGroup N}

/-- **A function holomorphic along the families of a set of pairs is analytic in the chart** at the
interior points of the preimage of the set. -/
theorem PairOn.HolomorphicAlong.analyticOnNhd_nearChart {n : ℕ} [NeZero n] {Y : Finset (Site n)}
    {D : Set (PairOn N Y)} {f : PairOn N Y → ℂ} (hf : PairOn.HolomorphicAlong G Set.univ D f)
    (hG : G.LieInput) (a : ℂ) :
    AnalyticOnNhd ℂ (fun v : NearForms n hG ↦ f (nearChart hG a Y v))
      (interior {v | nearChart hG a Y v ∈ D}) := fun _ hv ↦
  HolomorphicAlongFamilies.analyticAt_comp hf
    (Eventually.of_forall fun v ↦ differentiable_nearChart hG a Y v)
    (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hv) fun v h ↦
      ⟨h, nearChart_memComplexified hG a Y v⟩)

variable {S : Scales} {Y : Finset (Site S.size)} {j : ℕ} {β ρ₀ ρ ρ' : ℝ} {D : Set (PairOn N Y)}
  {P P' : Form1 N S.size × Form1 N S.size}

/-- **The points of the chart of a size less than `ρ₀` are interior**, if the pairs of the size
`ρ₀` lie in `D`: every point of the chart has a size at most a multiple of its norm
(`exists_isNearSize_norm`), and the sizes add. -/
theorem toNearForms_mem_interior (hG : G.LieInput)
    (hmem : ∀ {v : Form1 N S.size × Form1 N S.size}, IsNearSize G S Y j β ρ₀ v →
      nearPair (S.spacing 0 : ℂ) Y v.1 v.2 ∈ D)
    (hρ : ρ < ρ₀) (h : IsNearSize G S Y j β ρ P) :
    toNearForms hG P ∈ interior {v | nearChart hG (S.spacing 0 : ℂ) Y v ∈ D} := by
  obtain ⟨C, -, hC⟩ := exists_isNearSize_norm hG S Y j β
  have ht : Tendsto (fun v ↦ C * ‖v - toNearForms hG P‖) (𝓝 (toNearForms hG P)) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.2 hρ))] with v hv
  have hadd := ((hC (v - toNearForms hG P)).add hG h).mono (ρ' := ρ₀) (by linarith)
  refine (congrArg₂ (fun A J ↦ nearPair (S.spacing 0 : ℂ) Y A J ∈ D) ?_ ?_).mp (hmem hadd)
  · funext μ x
    simp [toNearForms_inl hG (b := (μ, x)) (h.fst_mem μ x)]
  · funext μ x
    simp [toNearForms_inr hG (b := (μ, x)) (h.snd_mem μ x)]

/-- The trivial pair is a pair of every size. -/
theorem trivial_mem_of_forall_isNearSize (hG : G.LieInput) (hρ₀ : 0 ≤ ρ₀)
    (hmem : ∀ {v : Form1 N S.size × Form1 N S.size}, IsNearSize G S Y j β ρ₀ v →
      nearPair (S.spacing 0 : ℂ) Y v.1 v.2 ∈ D) : PairOn.trivial ∈ D := by
  obtain ⟨C, -, hC⟩ := exists_isNearSize_norm hG S Y j β
  rw [← nearChart_zero hG (S.spacing 0 : ℂ) Y]
  exact hmem ((hC 0).mono (by simpa using hρ₀))

/-- **The mixed Cauchy estimate at the trivial pair** (Supplement, the proof of
`lem:cell-identity`(i)): let `f` be holomorphic along the families of the pairs of `D` and bounded
by `B` on `D`, and let `D` contain the pairs of the size `ρ₀`. The second derivative of `f` in the
chart at two directions of the sizes `ρ` and `ρ'` is at most `4 B ρρ'/ρ₀²`. -/
theorem PairOn.HolomorphicAlong.norm_secondForm_nearChart_le {f : PairOn N Y → ℂ} {B : ℝ}
    (hf : PairOn.HolomorphicAlong G Set.univ D f) (hB : ∀ q ∈ D, ‖f q‖ ≤ B) (hG : G.LieInput)
    (hmem : ∀ {v : Form1 N S.size × Form1 N S.size}, IsNearSize G S Y j β ρ₀ v →
      nearPair (S.spacing 0 : ℂ) Y v.1 v.2 ∈ D)
    (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) (hρ' : 0 < ρ') (h : IsNearSize G S Y j β ρ P)
    (h' : IsNearSize G S Y j β ρ' P') :
    ‖fderiv ℂ (fderiv ℂ fun v : NearForms S.size hG ↦ f (nearChart hG (S.spacing 0 : ℂ) Y v)) 0
      (toNearForms hG P) (toNearForms hG P')‖ ≤ 4 * B * (ρ * ρ' / ρ₀ ^ 2) := by
  have ha := hf.analyticOnNhd_nearChart hG (S.spacing 0 : ℂ)
  have hdisc (z : Fin 2 → ℂ) (hz₀ : ‖z 0‖ < ρ₀ / (2 * ρ)) (hz₁ : ‖z 1‖ < ρ₀ / (2 * ρ')) :
      z 0 • toNearForms hG P + z 1 • toNearForms hG P' ∈
        interior {v | nearChart hG (S.spacing 0 : ℂ) Y v ∈ D} := by
    rw [lt_div_iff₀ (by positivity)] at hz₀ hz₁
    rw [← map_smul, ← map_smul, ← map_add]
    exact toNearForms_mem_interior hG hmem (by linarith)
      ((h.smul hG (z 0)).add hG (h'.smul hG (z 1)))
  have h0 : (0 : NearForms S.size hG) ∈ interior {v | nearChart hG (S.spacing 0 : ℂ) Y v ∈ D} := by
    simpa using hdisc 0 (by rw [Pi.zero_apply, norm_zero]; positivity)
      (by rw [Pi.zero_apply, norm_zero]; positivity)
  have hc := ha.norm_mixedFDeriv_le_of_polydisc ![toNearForms hG P, toNearForms hG P']
    (fun _ ↦ 1) isOpen_interior (l := [0, 1]) (by simp)
    (r := ![ρ₀ / (2 * ρ), ρ₀ / (2 * ρ')]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> positivity) (x := 0)
    (fun z hz ↦ by simpa using hdisc z (hz 0 (by simp)) (hz 1 (by simp)))
    (M := B) fun v hv ↦ by
      have h : v ∈ {v | nearChart hG (S.spacing 0 : ℂ) Y v ∈ D} := interior_subset hv
      exact hB _ h
  have hd := (ha 0 h0).fderiv.differentiableAt
  have hmix : mixedFDeriv ℂ ![toNearForms hG P, toNearForms hG P'] (fun _ ↦ 1) [0, 1]
      (fun v ↦ f (nearChart hG (S.spacing 0 : ℂ) Y v)) 0 =
      fderiv ℂ (fderiv ℂ fun v ↦ f (nearChart hG (S.spacing 0 : ℂ) Y v)) 0
        (toNearForms hG P) (toNearForms hG P') := by
    simp [mixedFDeriv, fderiv_clm_apply hd (differentiableAt_const _)]
  rw [← hmix]
  refine hc.trans_eq ?_
  simp
  field_simp
  ring

end CoreLean.WilsonLoop

end
