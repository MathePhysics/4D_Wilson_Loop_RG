module

public import CoreLean.WilsonLoop.Core.MovedFamilyConstants
public import CoreLean.WilsonLoop.Core.RegularAverageSource
import CoreLean.WilsonLoop.Core.ChangeOfBaseCurrent
import CoreLean.WilsonLoop.Core.DivergenceFormsAffine

/-!
# The forms of the pull-back of a regular family

The pull-back `Π` of Supplement `eq:pull-back` maps the forms `(K, ψ, p)` of run B on `X⁺` to the
forms `(Q^{(2)}_1K, Q'_1ψ, 𝓛(U)ᵀp)` of run A on `X`. By Supplement `lem:regular-averages`(i) the
five numbers grow at most by the factor `2C`.

## Main statements

* `IsRegularAverageSetting.firstQp_mem_lieC`, `IsRegularAverageSetting.firstQ2_mem_lieC`,
  `IsRegularAverageSetting.torusLiftT_mem_lieC`: the three forms of run A have their values in `𝔤ᶜ`.
* `IsRegularAverageSetting.firstQ2_mem_of_near`: the values of `Q^{(2)}_1K` in a real subspace
  stable under `Ad` of `G`, such as `𝔤`, at a coarse site near `X`.
* `IsRegularAverageSetting.firstQ2_mem_lieC_of_near`: the same for `Q^{(2)}_1K` at a coarse site
  next to `X`, whose average reads `U` and `K` in the collar of `X`.
* `IsRegularAverageSetting.firstQ2_swap`: `Q^{(2)}_1K` is antisymmetric.
* `divergenceFormsOn_pullForms`: `Π` maps forms of size `γ` on `X⁺` to forms of size `2Cγ` on
  `X`.

## Implementation notes

The gauge field is given on the bonds of `X⁺` only. The averages and the lift do not distinguish it
from the gauge field on the whole lattice of `IsRegularAverageSetting.exists_isRegularAverage`. The
mean transports and the lift preserve `𝔤ᶜ` since they preserve every subspace which the links
stabilise; the threshold `√N α_r ≤ 1/512` of this step depends on `N` only.

## References

Supplement `lem:regular-averages`(i), `eq:pull-back`, `def:regular-families`,
`eq:two-form-average`, `lem:form-lift`(iv). Core `eq:block-average`, `lem:group-mean`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths BlockPaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

namespace IsRegularAverageSetting

variable {A : SeqDom} {s : A.IsLocalShift} {j : ℕ} {X : Set (Tor (ellT A.L A.mT))}
  {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ}

local notation "toA" => nn_succ_succ (hS A) A.mT A.k 0

/-! ### The values of the forms of the pull-back -/

/-- The plaquettes of the setting are small enough for the mean transports and the lift:
`2^{12} √N L² α_r/L^{2(j+1)} ≤ 1` if `√N α_r ≤ 1/512`, since `j ≥ 1` and `L ≥ 3`. -/
theorem curvature_le (h : IsRegularAverageSetting G s j X U αr)
    (hα : Real.sqrt N * αr ≤ 1 / 512) :
    4096 * Real.sqrt N * (2 * hS A + 1) ^ 2 * (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2) ≤ 1 := by
  have hL : (2 * (hS A : ℝ) + 1) = A.L := by exact_mod_cast (L_eq A).symm
  have hL₃ : (3 : ℝ) ≤ A.L := by exact_mod_cast A.three_le_L
  have hLj : (3 : ℝ) ≤ (A.L : ℝ) ^ j :=
    hL₃.trans (le_self_pow₀ (by linarith) (Nat.one_le_iff_ne_zero.1 h.one_le))
  have e : 4096 * Real.sqrt N * (A.L : ℝ) ^ 2 * (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2) =
      4096 * (Real.sqrt N * αr) / ((A.L : ℝ) ^ j) ^ 2 := by
    rw [pow_succ _ j, mul_pow]
    field_simp
  rw [hL, e, div_le_one (by positivity)]
  nlinarith

/-- A plaquette with its corners in the collar of `X` is a plaquette of `X⁺`. -/
private theorem plaqIn_of_cell {μ ν : Fin 4} {x : Site (SequenceAverages.N0 s.fine)}
    (hx : ∀ v ∈ plaqCell μ ν, ofs x v ∈ plusCollar s X) :
    PlaqIn (fineSet s.fine (plusDomain A X)) μ ν x :=
  plaqIn_mono s.fine plusCollar_subset (plaqIn_coe_iff.2 (plaqCorners_subset_of_forall_plaqCell hx))

/-- **`Q'₁ψ` has its values in `𝔤ᶜ` at the sites of `X`** if `ψ` has on `X⁺` (Core
`eq:block-average`): the mean transports stabilise `𝔤ᶜ`. -/
theorem firstQp_mem_lieC (h : IsRegularAverageSetting G s j X U αr) (hG : G.LieInput)
    (hα : Real.sqrt N * αr ≤ 1 / 512) {ψ : Form0 N (SequenceAverages.N0 s.fine)}
    (hψ : ∀ x ∈ fineSet s.fine (plusDomain A X), ψ x ∈ G.lieC)
    {y : Site (SequenceAverages.N0 A)} (hy : y ∈ fineSet A X) : firstQp U ψ y ∈ G.lieC := by
  obtain ⟨U', hU, H⟩ := h.exists_isRegularAverage
  obtain ⟨y, rfl⟩ : ∃ x, Site.cast toA x = y := ⟨y.cast (toA).symm, Site.cast_cast_symm _ y⟩
  have hy' : y ∈ coarseSites A X := mem_coarseSites.2 hy
  have e : firstQp U ψ (y.cast toA) = QpStep (hS A) A.mT (A.k + 1) 0 U' ψ y :=
    (Form0.castₗ_apply_cast toA _ y).trans
      (QpStep_congr_of_collar (four_mul_hS_add_two_le_nn s.fine A.k.succ_pos) hU
        (fun x hx ↦ mem_plusCollar_of_dinf_up_le hy' hx) ψ)
  refine Set.mem_of_eq_of_mem e ?_
  exact RelativeAverage.blockAvg_mem_of_adStabilizer (W := G.lieCSubmodule hG)
    (RelativeAverage.trans_mem_adStabilizer
      (fun ν z ↦ GaugeGroup.carrier_le_adStabilizer_lieC hG (H.isGField ν z))
      (RelativeAverage.goodAt_of_plaqBoundHS H.isGField.gauge (H.plaqBoundHS_regB hy')
        (h.curvature_le hα)))
    fun x ↦ hψ _ (plusCollar_subset (H.ofs_mem hy' fun σ ↦ by
      have := offP_inM (hS A) x σ
      omega))

/-- **`Q^{(2)}_1K` has its values in a real subspace `E` stable under `Ad` of `G`**, as `𝔤` and
`𝔤ᶜ` are, at a coarse site whose sites within `5L` of the centre of its block lie in the collar of
`X`, if `K` has on `X⁺` (Supplement `eq:two-form-average`), for plaquettes of the gauge field of any
size. The coarse site itself need not lie in `X`. -/
theorem firstQ2_mem_of_near (h : IsRegularAverageSetting G s j X U αr)
    {E : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ)} (hE : ∀ W ∈ G.carrier, ∀ Z ∈ E, Ad W Z ∈ E)
    {K : Form2 N (SequenceAverages.N0 s.fine)} {μ ν : Fin 4}
    (hK : ∀ x, PlaqIn (fineSet s.fine (plusDomain A X)) μ ν x → K μ ν x ∈ E)
    {z : Site (nn (hS A) A.mT (A.k + 1) 1)}
    (hz : ∀ x, Blocks.dinf x (up (hS A) A.mT (A.k + 1) 0 z) ≤ 5 * (2 * hS A + 1) →
      x ∈ plusCollar s X) : firstQ2 U K μ ν (z.cast toA) ∈ E := by
  obtain ⟨U', hU, H⟩ := h.exists_isRegularAverage
  have e : firstQ2 U K μ ν (z.cast toA) = Q2step (hS A) A.mT (A.k + 1) 0 U' K μ ν z :=
    (Form2.cast_apply_cast toA _ μ ν z).trans
      (Q2step_congr_of_dinf_le (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0) hU
        (fun x hx ↦ hz x (hx.trans (by omega))) rfl)
  rw [e]
  exact Q2step_mem hE H.isGField fun x a ha b hb ↦
    hK _ (plaqIn_of_cell fun _ hv ↦ hz _ (dinf_ofs_square_le _ x ha hb hv))

/-- **`Q^{(2)}_1K` has its values in `𝔤ᶜ` at a coarse site whose sites within `5L` of the centre
of its block lie in the collar of `X`**, if `K` has on `X⁺` (Supplement `eq:two-form-average`): the
case `E = 𝔤ᶜ` of `firstQ2_mem_of_near`. -/
theorem firstQ2_mem_lieC_of_near (h : IsRegularAverageSetting G s j X U αr) (hG : G.LieInput)
    {K : Form2 N (SequenceAverages.N0 s.fine)} {μ ν : Fin 4}
    (hK : ∀ x, PlaqIn (fineSet s.fine (plusDomain A X)) μ ν x → K μ ν x ∈ G.lieC)
    {z : Site (nn (hS A) A.mT (A.k + 1) 1)}
    (hz : ∀ x, Blocks.dinf x (up (hS A) A.mT (A.k + 1) 0 z) ≤ 5 * (2 * hS A + 1) →
      x ∈ plusCollar s X) : firstQ2 U K μ ν (z.cast toA) ∈ G.lieC :=
  h.firstQ2_mem_of_near (E := (G.lieCSubmodule hG).restrictScalars ℝ)
    (fun _ hW _ hZ ↦ G.Ad_mem_lieC_of_mem_carrier hW hZ) hK hz

/-- **`Q^{(2)}_1K` has its values in `𝔤ᶜ` at the plaquettes based in `X`** if `K` has on `X⁺`
(Supplement `eq:two-form-average`), for plaquettes of the gauge field of any size. -/
theorem firstQ2_mem_lieC (h : IsRegularAverageSetting G s j X U αr) (hG : G.LieInput)
    {K : Form2 N (SequenceAverages.N0 s.fine)} {μ ν : Fin 4}
    (hK : ∀ x, PlaqIn (fineSet s.fine (plusDomain A X)) μ ν x → K μ ν x ∈ G.lieC)
    {y : Site (SequenceAverages.N0 A)} (hy : y ∈ fineSet A X) : firstQ2 U K μ ν y ∈ G.lieC := by
  obtain ⟨y, rfl⟩ : ∃ x, Site.cast toA x = y := ⟨y.cast (toA).symm, Site.cast_cast_symm _ y⟩
  exact h.firstQ2_mem_lieC_of_near hG hK fun x hx ↦
    mem_plusCollar_of_dinf_up_le (mem_coarseSites.2 hy) (hx.trans (by omega))

/-- **`Q^{(2)}_1K` is antisymmetric at the plaquettes based in `X`** if `K` is on `X⁺`
(Supplement `eq:two-form-average`), for plaquettes of the gauge field of any size. -/
theorem firstQ2_swap (h : IsRegularAverageSetting G s j X U αr)
    {K : Form2 N (SequenceAverages.N0 s.fine)}
    {μ ν : Fin 4}
    (hK : ∀ x, PlaqIn (fineSet s.fine (plusDomain A X)) μ ν x → K ν μ x = -K μ ν x)
    {y : Site (SequenceAverages.N0 A)} (hy : y ∈ fineSet A X) :
    firstQ2 U K ν μ y = -firstQ2 U K μ ν y := by
  obtain ⟨U', -, H⟩ := h.exists_isRegularAverage
  obtain ⟨y, rfl⟩ : ∃ x, Site.cast toA x = y := ⟨y.cast (toA).symm, Site.cast_cast_symm _ y⟩
  have e (μ ν) : firstQ2 U K μ ν (y.cast toA) = Q2step (hS A) A.mT (A.k + 1) 0 U K μ ν y :=
    Form2.cast_apply_cast toA _ μ ν y
  exact (e ν μ).trans <| (Q2step_swap fun x a ha b hb ↦
    hK _ (plaqIn_of_cell fun _ ↦ H.ofs_square_mem (mem_coarseSites.2 hy) x ha hb)).trans
      (congrArg Neg.neg (e μ ν).symm)

/-- **`𝓛(U)ᵀp` has its values in `𝔤ᶜ` at the bonds based in `X`** if `p` has at the interior bonds
of `X⁺` (Supplement `lem:form-lift`(iv)). -/
theorem torusLiftT_mem_lieC (h : IsRegularAverageSetting G s j X U αr) (hG : G.LieInput)
    (hα : Real.sqrt N * αr ≤ 1 / 512) {p : Form1 N (SequenceAverages.N0 s.fine)}
    (hp : ∀ μ x, IsInteriorBond s.fine (fineSet s.fine (plusDomain A X)) μ x → p μ x ∈ G.lieC)
    (μ : Fin 4) {y : Site (SequenceAverages.N0 A)} (hy : y ∈ fineSet A X) :
    s.torusLiftT U p μ y ∈ G.lieC := by
  obtain ⟨U', hU, H⟩ := h.exists_isRegularAverage
  obtain ⟨y, rfl⟩ : ∃ x, Site.cast toA x = y := ⟨y.cast (toA).symm, Site.cast_cast_symm _ y⟩
  have hy' : y ∈ coarseSites A X := mem_coarseSites.2 hy
  have hn : 4 * hS A + 4 ≤ nn (hS A) A.mT (A.k + 1) 0 :=
    four_mul_hS_add_four_le_nn s.fine A.k.succ_pos
  have hU₅ : EqOnBondsIn (siteBox (up (hS A) A.mT (A.k + 1) 0 y) (5 * (2 * hS A + 1))) U U' :=
    hU.mono fun _ hx ↦ mem_plusCollar_of_dinf_up_le hy' ((mem_siteBox.1 hx).trans (by omega))
  have hlift := straightLiftT_congr_config (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0)
    (D := ⊤) (g := p) (Nat.succ_pos A.k) hn y hU₅ μ
  refine Set.mem_of_eq_of_mem ((s.torusLiftT_apply_cast U p μ y).trans hlift) ?_
  refine straightLiftT_mem_lieC (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0) hG
    (Nat.succ_pos A.k) H.isGField H.nonneg (h.curvature_le hα)
    (H.plaq_le.mono ?_ le_rfl) (fun κ b hb ↦ hp κ b ?_) μ
  · rintro _ ⟨v, hv, rfl⟩
    exact H.ofs_mem hy' fun σ ↦ by
      have := hv σ
      dsimp only at this
      omega
  · exact isInteriorBond_of_dinf_up_add_two_le hy' κ ((Nat.add_le_add_right hb 2).trans (by omega))

end IsRegularAverageSetting

/-! ### The five numbers -/

/-- **`Π` maps forms of size `γ` on `X⁺` to forms of size `2Cγ` on `X`** (Supplement
`lem:regular-averages`(i) read on `DivergenceFormsOn`; its proof uses `α_r ≤ c_ra ≤ 1 ≤ C_ra`
from `RegularAverageConstants`). The smallness `√N α_r ≤ 1/512` is used for the values in `𝔤ᶜ` of
`Q'₁ψ` and `𝓛(U)ᵀp` only. It is a separate hypothesis, since `RegularAverageConstants` states
bounds of norms for `α_r ≤ c` and nothing on the values in `𝔤ᶜ`. It follows from `α_r ≤ c₁₃`
(`sqrt_mul_spaceStabilityC13_le`), which `lem:moved-families` assumes. -/
theorem divergenceFormsOn_pullForms [NeZero N] {C c : ℝ} {A : SeqDom} (s : A.IsLocalShift)
    (hR : RegularAverageConstants G A.L C c) (hG : G.LieInput) {j : ℕ}
    {X : Set (Tor (ellT A.L A.mT))} {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ}
    (hset : IsRegularAverageSetting G s j X U αr) (hαrc : αr ≤ c)
    (hαrN : Real.sqrt N * αr ≤ 1 / 512) {β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 1) {γ : ℝ}
    {J : Form1 N (SequenceAverages.N0 s.fine)} {K : Form2 N (SequenceAverages.N0 s.fine)}
    {ψ : Form0 N (SequenceAverages.N0 s.fine)} {p : Form1 N (SequenceAverages.N0 s.fine)}
    (hD : DivergenceFormsOn s.fine hG β (plusDomain A X) U (j + 1) γ J K ψ p) :
    DivergenceFormsOn A hG β X (s.twoRunAverage U) j (2 * C * γ)
      (Ds2 (aC A) (s.twoRunAverage U) (firstQ2 U K) + D0 (aC A) (s.twoRunAverage U) (firstQp U ψ) +
        s.torusLiftT U p)
      (firstQ2 U K) (firstQp U ψ) (s.torusLiftT U p) := by
  obtain ⟨hψs, hKs, hψh, hKh⟩ := hR.source s rfl hset hαrc hβ K ψ
  have hps := hR.lift s rfl hset hαrc p
  have hC := hR.one_le
  have hγ := hD.nonneg
  have hsp : sp s.fine.L s.fine.k (j + 1) = sp A.L A.k j := A.sp_shift j
  have hj := Lattices.sp_pos (k := A.k) A.Lpos j
  have hγC : γ ≤ C * γ := le_mul_of_one_le_left hγ hC
  have hδ : αr * (a0 A / sp A.L A.k j) ≤ 1 :=
    (mul_le_of_le_one_left (div_nonneg (a0_pos A).le hj.le) (hαrc.trans hR.le_one)).trans
      ((div_le_one hj).2 (a0_le_sp j))
  -- a supremum, and a Hölder number with its error
  have hsup {a b : ℝ} (hab : a ≤ b) (hb : sp s.fine.L s.fine.k (j + 1) ^ 2 * b ≤ γ) :
      sp A.L A.k j ^ 2 * a ≤ 2 * C * γ := by
    rw [hsp] at hb
    linarith [mul_le_mul_of_nonneg_left hab (sq_nonneg (sp A.L A.k j))]
  have hhol {a b m : ℝ} (hab : a ≤ b + C * αr * (a0 A / sp A.L A.k j) * m) (hm : 0 ≤ m)
      (hb : sp s.fine.L s.fine.k (j + 1) ^ 2 * b ≤ γ)
      (hm' : sp s.fine.L s.fine.k (j + 1) ^ 2 * m ≤ γ) :
      sp A.L A.k j ^ 2 * a ≤ 2 * C * γ := by
    rw [hsp] at hb hm'
    calc sp A.L A.k j ^ 2 * a
        ≤ sp A.L A.k j ^ 2 * (b + C * αr * (a0 A / sp A.L A.k j) * m) := by gcongr
      _ = sp A.L A.k j ^ 2 * b +
          C * (αr * (a0 A / sp A.L A.k j)) * (sp A.L A.k j ^ 2 * m) := by ring
      _ ≤ γ + C * 1 * γ := by gcongr
      _ ≤ 2 * C * γ := by linarith
  refine
    { K_mem := fun μ ν x hne hx ↦ hset.firstQ2_mem_lieC hG (hD.K_mem μ ν · hne) hx.1
      ψ_mem := fun x hx ↦ hset.firstQp_mem_lieC hG hαrN hD.ψ_mem hx
      p_mem := fun μ x hx ↦ hset.torusLiftT_mem_lieC hG hαrN hD.p_mem μ hx.1.1
      eq := fun _ _ _ ↦ rfl
      K_sup := hsup hKs hD.K_sup
      K_holder := hhol hKh (supOn_nonneg fun _ ↦ norm_nonneg _) hD.K_holder hD.K_sup
      ψ_sup := hsup hψs hD.ψ_sup
      ψ_holder := hhol hψh (supOn_nonneg fun _ ↦ norm_nonneg _) hD.ψ_holder hD.ψ_sup
      p_sup := ?_
      K_skew := fun μ ν x hne hx ↦ hset.firstQ2_swap (hD.K_skew μ ν · hne) hx.1 }
  have hp := hD.p_sup
  rw [hsp] at hp
  calc sp A.L A.k j ^ 3 * supInteriorOn A X (s.torusLiftT U p)
      ≤ sp A.L A.k j ^ 3 * (C * supInteriorOn s.fine (plusDomain A X) p) := by gcongr
    _ = C * (sp A.L A.k j ^ 3 * supInteriorOn s.fine (plusDomain A X) p) := by ring
    _ ≤ C * γ := by gcongr
    _ ≤ 2 * C * γ := by linarith

end WilsonLoop

end CoreLean
