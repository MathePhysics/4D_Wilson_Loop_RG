module

public import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
public import CoreLean.WilsonLoop.Core.ScaleSite
public import CoreLean.WilsonLoop.Core.SecondOrderLocality
public import CoreLean.WilsonLoop.Core.UnitAverageTransfer
public import CoreLean.WilsonLoop.Core.UnitMapsAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.MemSubmoduleReal

/-!
# The second-order part of the average of the unit lattice, lifted to the central bonds

The second term of the form of the unit lattice (Core `eq:unit-form`) is a pairing with
`h C̃^{(2)}(B, B')`, where `C̃^{(2)}` is the second-order part of the average (Core
`def:unit-average`(i)) and `h` lifts the fields on the bonds of the block lattice to the central
bonds (Core `def:unit-average`(ii)).  This file states its locality and its reality.

## Main definitions

* `unitSecondOrderL2`: `h C̃^{(2)}`, projected to `𝔤`, as a bilinear map of the `𝔤`-valued
  `1`-forms.

## Main statements

* `unitC2Bilin_apply_eq_of_agree`, `unitH_unitC2Bilin_apply_eq_of_agree`: `C̃^{(2)}` and
  `h C̃^{(2)}` are one local function on all the tori.
* `unitC2Bilin_apply_mem`: `C̃^{(2)}` preserves the real subspaces which the average preserves.
* `valForm1L2_unitSecondOrderL2_one`: at the trivial configuration `h C̃^{(2)}` preserves `𝔤`.
* `analyticAt_unitSecondOrderL2`: `h C̃^{(2)}` is real analytic along the families through `1`.

## References

Core `def:unit-average`(i), (ii), `lem:unit-average-bond`(i), (iv), `prop:relative-average`(viii),
`eq:unit-form`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup LatticePaths Lattices MultiscaleAverages RelativeAverage

variable {N : ℕ} {r : ℝ} {L m m' : ℕ} [NeZero (L * m)] [NeZero (L * m')]

/-! ### Locality -/

section Locality

/-- **`C̃` is one function of the configuration and the form on the box of a bond** (Core
`def:unit-average`(i), `prop:relative-average`(viii)). -/
theorem unitC_apply_eq_of_agree (hL : Odd L) (hm : 2 ≤ m) (hm' : 2 ≤ m') {V : Config N (L * m)}
    {V' : Config N (L * m')} {B : Form1 N (L * m)} {B' : Form1 N (L * m')} (μ : Fin 4) {y : Site m}
    {y' : Site m'} (h : Agree (L / 2) V B (scaleSite L y) V' B' (scaleSite L y')) :
    unitC r L V B μ y = unitC r L V' B' μ y' := by
  simp only [unitC, Pi.sub_apply, Pi.smul_apply, unitAvgLog_eq_of_agree hL μ h,
    unitQ_apply_eq_of_agree hL hm hm' μ h]

/-- **`C̃^{(2)}` is one function of the configuration and the two forms on the box of a bond** (Core
`def:unit-average`(i), `prop:relative-average`(viii)): on two tori which contain the boxes without
overlap. -/
theorem unitC2Bilin_apply_eq_of_agree (hL : Odd L) (hm : 4 < m) (hm' : 4 < m')
    {V : Config N (L * m)} {V' : Config N (L * m')} {B₁ B₂ : Form1 N (L * m)}
    {B₁' B₂' : Form1 N (L * m')} (μ : Fin 4) {y : Site m} {y' : Site m'}
    (hV : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((2 * L : ℕ) : ℤ)) → ∀ ν,
      V' ν (ofs (scaleSite L y') v) = V ν (ofs (scaleSite L y) v))
    (h₁ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((2 * L : ℕ) : ℤ)) → ∀ ν,
      B₁' ν (ofs (scaleSite L y') v) = B₁ ν (ofs (scaleSite L y) v))
    (h₂ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((2 * L : ℕ) : ℤ)) → ∀ ν,
      B₂' ν (ofs (scaleSite L y') v) = B₂ ν (ofs (scaleSite L y) v)) :
    unitC2Bilin r L V' B₁' B₂' μ y' = unitC2Bilin r L V B₁ B₂ μ y := by
  have hL0 := hL.pos
  have hbox {v : Fin 4 → ℤ} (hv : InR (L / 2) v) (i : Fin 4) : |v i| ≤ ((2 * L : ℕ) : ℤ) := by
    have := hv i
    rw [abs_le]
    omega
  rw [unitC2Bilin_apply, unitC2Bilin_apply]
  refine congrArg _ (GridMaps.fderiv_fderiv_eq_of_agree (R := 2 * L) (y := scaleSite L y)
    (y' := scaleSite L y') (by nlinarith) (by nlinarith) (fun A A' h ↦ ?_) h₁ h₂)
  exact (unitC_apply_eq_of_agree hL (by omega) (by omega) μ fun v hv ν ↦
    ⟨(hV v (hbox hv) ν).symm, (h v (hbox hv) ν).symm⟩).symm

variable [NeZero m] [NeZero m']

/-- The first end of the central bond of `(μ, y + k)` is at the displacement `L k + ⌊L/2⌋ e_μ` from
the centre `L y`. -/
theorem unitCentralBond_ofs (μ : Fin 4) (y : Site m) (k : Fin 4 → ℤ) :
    unitCentralBond L (μ, ofs y k) =
      (μ, ofs (scaleSite L y) fun σ ↦ L * k σ + ((if σ = μ then L / 2 else 0 : ℕ) : ℤ)) := by
  have e := unitCentralBond_snd_add_nsmul (L := L) (μ, ofs y k) 0
  rw [zero_smul, add_zero, add_zero] at e
  refine Prod.ext rfl (e.trans ?_)
  rw [ofs_scaleSite_ofs]
  refine congrArg _ (funext fun σ ↦ ?_)
  simp [Pi.single_apply]

/-- **`h C̃^{(2)}` is one local function on all the tori** (Core `def:unit-average`(i), (ii),
`prop:relative-average`(viii)): at the displacement `o` from the centre of a block it depends on the
configuration and the two forms on a box around that centre. -/
theorem unitH_unitC2Bilin_apply_eq_of_agree (hL : Odd L) (hm : 4 < m) (hm' : 4 < m')
    {V : Config N (L * m)} {V' : Config N (L * m')} {B₁ B₂ : Form1 N (L * m)}
    {B₁' B₂' : Form1 N (L * m')} (μ : Fin 4) {y : Site m} {y' : Site m'} {R : ℕ} {o : Fin 4 → ℤ}
    (ho : ∀ i, |o i| ≤ (R : ℤ))
    (hV : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + 3 * L : ℕ) : ℤ)) → ∀ ν,
      V' ν (ofs (scaleSite L y') v) = V ν (ofs (scaleSite L y) v))
    (h₁ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + 3 * L : ℕ) : ℤ)) → ∀ ν,
      B₁' ν (ofs (scaleSite L y') v) = B₁ ν (ofs (scaleSite L y) v))
    (h₂ : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((R + 3 * L : ℕ) : ℤ)) → ∀ ν,
      B₂' ν (ofs (scaleSite L y') v) = B₂ ν (ofs (scaleSite L y) v)) :
    unitH r L V' Finset.univ (unitC2Bilin r L V' B₁' B₂') μ (ofs (scaleSite L y') o) =
      unitH r L V Finset.univ (unitC2Bilin r L V B₁ B₂) μ (ofs (scaleSite L y) o) := by
  by_cases h : ∀ σ, (L : ℤ) ∣ o σ - ((if σ = μ then L / 2 else 0 : ℕ) : ℤ)
  · choose k hk using h
    have hko : o = fun σ ↦ L * k σ + ((if σ = μ then L / 2 else 0 : ℕ) : ℤ) :=
      funext fun σ ↦ by have := hk σ; omega
    have hb {v : Fin 4 → ℤ} (hv : ∀ i, |v i| ≤ ((2 * L : ℕ) : ℤ)) (i : Fin 4) :
        |L * k i + v i| ≤ ((R + 3 * L : ℕ) : ℤ) := by
      have h1 := ho i
      have h2 := hv i
      have h3 := hk i
      have h4 : (((if i = μ then L / 2 else 0 : ℕ)) : ℤ) ≤ L := by split_ifs <;> omega
      have h5 : (0 : ℤ) ≤ ((if i = μ then L / 2 else 0 : ℕ) : ℤ) := Int.natCast_nonneg _
      rw [abs_le] at h1 h2 ⊢
      push_cast at h2 ⊢
      constructor <;> linarith
    have hc := unitH_apply_unitCentralBond (r := r) (V := V) hL
      (Finset.mem_univ (μ, ofs y k)) (unitC2Bilin r L V B₁ B₂)
    have hc' := unitH_apply_unitCentralBond (r := r) (V := V') hL
      (Finset.mem_univ (μ, ofs y' k)) (unitC2Bilin r L V' B₁' B₂')
    rw [unitCentralBond_ofs, ← hko] at hc hc'
    refine hc'.trans (Eq.trans ?_ hc.symm)
    have hV' (v : Fin 4 → ℤ) (hv : ∀ i, |v i| ≤ ((2 * L : ℕ) : ℤ)) (ν : Fin 4) :
        V' ν (ofs (scaleSite L (ofs y' k)) v) = V ν (ofs (scaleSite L (ofs y k)) v) := by
      rw [ofs_scaleSite_ofs, ofs_scaleSite_ofs]; exact hV _ (hb hv) ν
    rw [unitQc_eq_of_forall_inR (c := (μ, ofs y' k)) (c' := (μ, ofs y k)) (V' := V) hL (by omega)
      (by omega) rfl fun v hv ν ↦ hV' v (fun i ↦ by
        have := hv i; have := hL.pos; rw [abs_le]; omega) ν]
    refine congrArg _ (unitC2Bilin_apply_eq_of_agree hL hm hm' μ hV' ?_ ?_)
    · intro v hv ν
      rw [ofs_scaleSite_ofs, ofs_scaleSite_ofs]; exact h₁ _ (hb hv) ν
    · intro v hv ν
      rw [ofs_scaleSite_ofs, ofs_scaleSite_ofs]; exact h₂ _ (hb hv) ν
  · have h0 {l : ℕ} [NeZero l] [NeZero (L * l)] (x : Site l) (c : Fin 4 × Site l) :
        unitCentralBond L c ≠ (μ, ofs (scaleSite L x) o) :=
      fun hc ↦ h ((exists_unitCentralBond_eq_iff μ x o).1 ⟨c, hc⟩)
    rw [unitH_apply_of_forall_ne fun c _ ↦ h0 y c, unitH_apply_of_forall_ne fun c _ ↦ h0 y' c]

end Locality

/-! ### Reality -/

section Reality

variable {V : Config N (L * m)}

/-- **`C̃^{(2)}` preserves a closed real subspace `S`** (Core `lem:unit-average-bond`(iv), for
`S = 𝔤`): if the left side of `eq:unit-average` at the bond `c` lies in `S` for the small forms with
values in `S` on the bonds of `B^1(c)`, then `C̃^{(2)}(B, B')(c) ∈ S` for the forms with values in
`S` there. -/
theorem unitC2Bilin_apply_mem {c : Fin 4 × Site m} {S : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ)}
    {a : ℝ} (hS : IsClosed (S : Set (Matrix (Fin N) (Fin N) ℂ))) (ha : 0 < a)
    (hF : ∀ B, Form1.ValuedIn (blockPair L c.1 c.2) S B → blockNorm L c B < a →
      unitAvgLog r L V B c.1 c.2 ∈ S) {B B' : Form1 N (L * m)}
    (hB : Form1.ValuedIn (blockPair L c.1 c.2) S B)
    (hB' : Form1.ValuedIn (blockPair L c.1 c.2) S B') :
    unitC2Bilin r L V B B' c.1 c.2 ∈ S := by
  rw [unitC2Bilin_apply, show ((2 : ℂ))⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.coe_smul]
  refine S.smul_mem _ (fderiv_fderiv_apply_mem_of_eventually_ofReal_smul_add_mem hS ?_)
  have hℓ : Continuous fun p : ℝ × ℝ ↦ (0 : Form1 N (L * m)) + (p.1 : ℂ) • B + (p.2 : ℂ) • B' := by
    fun_prop
  have h0 : (0 : ℝ × ℝ) ∈ (fun p : ℝ × ℝ ↦ (0 : Form1 N (L * m)) + (p.1 : ℂ) • B +
      (p.2 : ℂ) • B') ⁻¹' {B | blockNorm L c B < a} := by
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero,
      Complex.ofReal_zero, zero_smul, add_zero, blockNorm_zero] using ha
  filter_upwards [((isOpen_setOf_blockNorm_lt c a).preimage hℓ).mem_nhds h0] with p hp
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, zero_add] at hp ⊢
  refine unitC_apply_mem hS ha hF (fun σ w hw hw' ↦ ?_) hp
  exact S.add_mem (hB.ofReal_smul p.1 σ w hw hw') (hB'.ofReal_smul p.2 σ w hw hw')

variable [NeZero N] [NeZero m] {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero N] [NeZero m] in
include hG in
/-- **`C̃^{(2)}` at the trivial configuration preserves `𝔤`** (Core
`lem:unit-average-bond`(iv)). -/
theorem unitC2Bilin_one_apply_mem_lie (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    {B B' : Form1 N (L * m)} (hB : ∀ σ w, B σ w ∈ G.lie) (hB' : ∀ σ w, B' σ w ∈ G.lie)
    (μ : Fin 4) (y : Site m) : unitC2Bilin r L 1 B B' μ y ∈ G.lie := by
  have h := isNearTrivialWith_one_of_norm_sub_one_le (G := G) (V := (1 : Config N (L * m)))
    (ε := 0) (by norm_num) (fun σ w ↦ by simp) (μ, y)
  exact unitC2Bilin_apply_mem (c := (μ, y)) (S := lieSubmodule hG) hG.isClosed_lie
    (unitRadius_pos hr.pos hL.pos)
    (fun _ hA hAr ↦ h.unitAvgLog_apply_mem_lie hG hr hL hm
      (by linarith [unitRadius_pos hr.pos hL.pos])
      (fun σ w _ _ ↦ by simpa [Config.val_one, LogM_one] using G.zero_mem_lie) hA hAr)
    (fun σ w _ _ ↦ hB σ w) fun σ w _ _ ↦ hB' σ w

variable (r L V) in
/-- **The second-order part `h C̃^{(2)}` of the average of the unit lattice, lifted to the central
bonds**, on the `𝔤`-valued `1`-forms (Core `def:unit-average`(i), (ii), `eq:unit-form`).

The values are projected to `𝔤` at every bond (`LieSpace.projForm1L2`), so that at a configuration
which is not real the part of `h C̃^{(2)}` outside `𝔤` is dropped.  Where the average is real, `h`
and `C̃^{(2)}` preserve `𝔤` (`IsRealUnitAverage.unitH_apply_mem_lie`, and `unitC2Bilin_apply_mem`
with Core `lem:unit-average-bond`(iv)) and the projection is the identity: at the trivial
configuration this is `valForm1L2_unitSecondOrderL2_one`. -/
def unitSecondOrderL2 :
    LieSpace.L2 hG (Fin 4 × Site (L * m)) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site (L * m)) →ₗ[ℝ]
      LieSpace.L2 hG (Fin 4 × Site (L * m)) :=
  ((LinearMap.restrictScalars₁₂ ℝ ℝ (unitC2Bilin r L V)).compl₁₂ (LieSpace.valForm1L2 hG _)
    (LieSpace.valForm1L2 hG _)).compr₂ (LieSpace.projForm1L2 hG _ ∘ₗ
      (unitH r L V Finset.univ).toLinearMap.restrictScalars ℝ)

omit [NeZero N] in
theorem unitSecondOrderL2_apply (A B : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    unitSecondOrderL2 r L V hG A B = LieSpace.projForm1L2 hG _ (unitH r L V Finset.univ
      (unitC2Bilin r L V (LieSpace.valForm1L2 hG _ A) (LieSpace.valForm1L2 hG _ B))) :=
  rfl

omit [NeZero N] in
/-- **At the trivial configuration `h C̃^{(2)}` has values in `𝔤`** (Core
`lem:unit-average-bond`(iv)). -/
theorem valForm1L2_unitSecondOrderL2_one (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (A B : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    LieSpace.valForm1L2 hG _ (unitSecondOrderL2 r L 1 hG A B) = unitH r L 1 Finset.univ
      (unitC2Bilin r L 1 (LieSpace.valForm1L2 hG _ A) (LieSpace.valForm1L2 hG _ B)) := by
  rw [unitSecondOrderL2_apply]
  refine LieSpace.valForm1L2_projForm1L2_of_mem ?_
  exact (isRealUnitAverage_one hG hr hL hm _).unitH_apply_mem_lie hG fun c _ ↦
    unitC2Bilin_one_apply_mem_lie hG hr hL hm (LieSpace.valForm1L2_apply_mem A)
      (LieSpace.valForm1L2_apply_mem B) _ _

omit [NeZero N] in
/-- **`h C̃^{(2)}` is real analytic in the configuration** (Core `lem:unit-average-bond`(i)): along
a family of configurations with values real analytic at `p₀` which is trivial at `p₀`. -/
theorem analyticAt_unitSecondOrderL2 (hr : 0 < r) (hr₁ : r ≤ 1) (hL : Odd L) (hm : 2 ≤ m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → Config N (L * m)} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) p₀) (h1 : U p₀ = 1)
    (A B : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    AnalyticAt ℝ (fun p ↦ unitSecondOrderL2 r L (U p) hG A B) p₀ := by
  refine ((LieSpace.projForm1L2 hG (L * m)).toContinuousLinearMap.analyticAt _).comp ?_
  refine Config.analyticAt_comp_of_forall_analyticAt (U := U) (F := fun V ↦
    unitH r L V Finset.univ (unitC2Bilin r L V (LieSpace.valForm1L2 hG _ A)
      (LieSpace.valForm1L2 hG _ B))) (fun _ _ hV hV₀ ↦ ?_) hU
  have h0 := hV₀.trans h1
  exact analyticAt_unitH_comp hL hr₁ hV (fun c _ ↦ by rw [h0]; exact Config.avgLoopsLtAt_one hr)
    (fun c _ ↦ by rw [h0]; exact isUnit_smul_unitQc_one hL hm hr c)
    (analyticAt_unitC2Bilin_comp hL hr₁ hV
      (fun μ y ↦ by rw [h0]; exact Config.avgLoopsLtAt_one hr)
      analyticAt_const analyticAt_const)

end Reality

end CoreLean.WilsonLoop
