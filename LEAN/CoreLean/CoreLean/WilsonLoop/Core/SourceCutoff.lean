module

public import CoreLean.KindsSources
public import CoreLean.LocalUnitsCubeGeom
public import CoreLean.SmallPlaquettes
public import CoreLean.WilsonLoop.Core.TopLayerScale
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace
public import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# A source in divergence form, cut off at the scale of the blocks

The conditions of Core `def:operator-triple` measure a source `(K, ψ, p)` in divergence form in the
norm on a set `Y`, the enlargement of the set `Z` of the triple.  This norm compares two sites only
if both lie in `Y`, while the block norms `[𝔰]_y` of the walk expansions read whole windows
`Δ̃(y)`, also those across the boundary of `Y`.  So the source has to be cut off without a jump.
Here it is multiplied by a function `χ` which vanishes off `Y` and varies by at most `|x - x'|₁/a_y`
on the window of `y`.  The norm on every set is then bounded by the norm on `Y`, for the Hölder
exponents `β ≤ 1`, and so are all block norms.

## Main definitions

* `WalkFamilies.IsBlockCutoff`: a cutoff function at the scale of the blocks.
* `WalkFamilies.sourceMul`: the source `χ𝔰`.

## Main statements

* `WalkFamilies.retainedTripleSetHolder_smul_le`, `WalkFamilies.sourceNorm_sourceMul_le`:
  `‖χ𝔰‖_{Y'} ≤ (Γ + 2)‖𝔰‖_Y`, with a bound `Γ` of the transports in the windows.
* `WalkFamilies.exists_isBlockCutoff`: for a sequence with a single layer, a cutoff function which
  is `1` on a given set and vanishes at the distance of one spacing from it.
* `WilsonLoop.exists_cutoff_source`: a source which agrees with `𝔰` near `Z`, vanishes off the
  enlargement of `Z`, and has all block norms bounded by the norm of `𝔰` on the enlargement.

## Implementation notes

The sharp cut `srcTrunc` does not change the norm on `Y`, but the block norms of the windows across
the boundary of `Y` see its jump.  The bound `divBlock_le_sourceNorm` therefore asks that the window
lies in `Y`; it is applied here to `χ𝔰` on the whole torus.

## References

* Supplement `lem:two-run-parameter-operators`; Core `def:operator-triple`,
  `def:divergence-kinds`(iv), `eq:local-holder-norm`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal Transports

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WalkFamilies

/-! ### Cutoff functions at the scale of the blocks -/

/-- **A cutoff function at the scale of the blocks**: `χ` has values in `[0, 1]`, vanishes at the
sites outside `Y`, and satisfies `|χ(x') - χ(x)| ≤ |x - x'|₁/a_y` on the window `Δ̃(y)` of each
point `y` of the determining set, with the spacing `a_y` in units of `a₀`. -/
structure IsBlockCutoff (Y : Set (Tor (ellT S.L S.mT)))
    (χ : Site (SequenceAverages.N0 S) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ χ x
  le_one : ∀ x, χ x ≤ 1
  eq_zero : ∀ x, S.ef x ∉ Y → χ x = 0
  abs_sub_le : ∀ y : Bp S, ∀ x ∈ blockTilde y, ∀ x' ∈ blockTilde y,
    |χ x' - χ x| ≤ (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1

/-- **Cutoff functions of a sequence with a single layer**: for every set `E` there is a cutoff
function which is `1` on `E` and vanishes at the distance `a_n` from `E`. -/
theorem exists_isBlockCutoff {n : ℕ} (hsc : ∀ x, S.toDomSeq.sc x = n)
    (E : Set (Tor (ellT S.L S.mT))) :
    ∃ χ, IsBlockCutoff (Metric.thickening (sp S.L S.k n) E) χ ∧ ∀ x, S.ef x ∈ E → χ x = 1 := by
  have ha : 0 < sp S.L S.k n := Lattices.sp_pos S.Lpos n
  refine ⟨fun x ↦ thickenedIndicator ha E (S.ef x), ⟨fun x ↦ NNReal.coe_nonneg _, fun x ↦ ?_,
    fun x hx ↦ ?_, fun y x _ x' _ ↦ ?_⟩, fun x hx ↦ ?_⟩
  · exact_mod_cast thickenedIndicator_le_one ha E (S.ef x)
  · exact_mod_cast thickenedIndicator_zero ha E hx
  · have h := (lipschitzWith_thickenedIndicator ha E).dist_le_mul (S.ef x) (S.ef x')
    rw [dist_comm, NNReal.dist_eq, NNReal.coe_inv, Real.coe_toNNReal _ ha.le,
      dist_ef_le_dinf] at h
    refine h.trans ?_
    have hη : 0 < eta S.L S.k := SequenceAverages.a0_pos S
    have hd : (Blocks.dinf x x' : ℝ) ≤ Blocks.d1 x x' := by exact_mod_cast Blocks.dinf_le_d1 x x'
    rw [hsc, sp, mul_inv, div_eq_inv_mul]
    calc ((S.L : ℝ) ^ n)⁻¹ * (eta S.L S.k)⁻¹ * (Blocks.dinf x x' * eta S.L S.k)
        = ((S.L : ℝ) ^ n)⁻¹ * Blocks.dinf x x' := by field_simp
      _ ≤ _ := by gcongr
  · exact congrArg NNReal.toReal (thickenedIndicator_one ha E hx)

/-! ### The norm of a function which is cut off -/

section Holder

variable {Y : Set (Tor (ellT S.L S.mT))} {χ : Site (SequenceAverages.N0 S) → ℝ}
  {V : Config N (SequenceAverages.N0 S)} {w : Bp S → ℝ} {β Γ : ℝ}

/-- The difference of `χf` at two sites, transported by `g`: the difference of `f` occurs only if
`χ` vanishes at neither of them. -/
private theorem norm_Ad_smul_sub_smul_le {g : Matˣ} {A B : Mat} {s t D v m : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (hst : |s - t| ≤ D) (hΓ : 0 ≤ Γ) (hm : 0 ≤ m)
    (hg : ‖Ad g A‖ ≤ Γ * ‖A‖) (hA : s ≠ 0 → ‖A‖ ≤ v) (hB : t ≠ 0 → ‖B‖ ≤ v)
    (hAB : s ≠ 0 → t ≠ 0 → ‖Ad g A - B‖ ≤ m) (hv : 0 ≤ v) :
    ‖Ad g ((s : ℂ) • A) - (t : ℂ) • B‖ ≤ m + D * ((Γ + 1) * v) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hst
  have hsD : t = 0 → s ≤ D := fun h ↦ by simpa [h, abs_of_nonneg hs] using hst
  have htD : s = 0 → t ≤ D := fun h ↦ by simpa [h, abs_of_nonneg ht] using hst
  have hn {r : ℝ} (hr : 0 ≤ r) (X : Mat) : ‖(r : ℂ) • X‖ = r * ‖X‖ := by
    rw [norm_smul, Complex.norm_of_nonneg hr]
  rw [Ad_smul]
  by_cases hs0 : s = 0
  · by_cases ht0 : t = 0
    · simp only [hs0, ht0, Complex.ofReal_zero, zero_smul, sub_zero, norm_zero]
      positivity
    · rw [hs0, Complex.ofReal_zero, zero_smul, zero_sub, norm_neg, hn ht]
      calc t * ‖B‖ ≤ D * v := mul_le_mul (htD hs0) (hB ht0) (norm_nonneg _) hD
        _ ≤ m + D * ((Γ + 1) * v) := by nlinarith [mul_nonneg hD (mul_nonneg hΓ hv)]
  by_cases ht0 : t = 0
  · rw [ht0, Complex.ofReal_zero, zero_smul, sub_zero, hn hs]
    calc s * ‖Ad g A‖ ≤ D * (Γ * v) :=
          mul_le_mul (hsD ht0) (hg.trans (by gcongr; exact hA hs0)) (norm_nonneg _) hD
      _ ≤ m + D * ((Γ + 1) * v) := by nlinarith [mul_nonneg hD hv]
  have e : (s : ℂ) • Ad g A - (t : ℂ) • B = (s : ℂ) • (Ad g A - B) + ((s - t : ℝ) : ℂ) • B := by
    push_cast
    module
  rw [e]
  calc _ ≤ s * ‖Ad g A - B‖ + |s - t| * ‖B‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [hn hs, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 * m + D * v := by
        gcongr
        exacts [hAB hs0 ht0, hB ht0]
    _ ≤ m + D * ((Γ + 1) * v) := by nlinarith [mul_nonneg hD (mul_nonneg hΓ hv)]

/-- The Hölder quotient of `χf` at two sites whose distance is the part `D ≤ 1` of the spacing: for
`β ≤ 1` the variation `D` of `χ` pays for the factor `D^{-β}`. -/
private theorem rpow_mul_norm_Ad_smul_sub_smul_le {g : Matˣ} {A B : Mat} {s t D v m : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (hst : |s - t| ≤ D) (hD0 : 0 < D) (hD1 : D ≤ 1)
    (hβ : β ≤ 1) (hΓ : 0 ≤ Γ) (hm : 0 ≤ m) (hg : ‖Ad g A‖ ≤ Γ * ‖A‖) (hA : s ≠ 0 → ‖A‖ ≤ v)
    (hB : t ≠ 0 → ‖B‖ ≤ v) (hAB : s ≠ 0 → t ≠ 0 → D ^ (-β) * ‖Ad g A - B‖ ≤ m) (hv : 0 ≤ v) :
    D ^ (-β) * ‖Ad g ((s : ℂ) • A) - (t : ℂ) • B‖ ≤ m + (Γ + 1) * v := by
  have hP : 0 < D ^ (-β) := Real.rpow_pos_of_pos hD0 _
  have hPD : D ^ (-β) * D ≤ 1 := by
    rw [← Real.rpow_add_one hD0.ne']
    exact Real.rpow_le_one hD0.le hD1 (by linarith)
  have h := norm_Ad_smul_sub_smul_le (m := (D ^ (-β))⁻¹ * m) hs hs1 ht hst hΓ (by positivity) hg
    hA hB (fun h' h ↦ (le_inv_mul_iff₀ hP).2 (hAB h' h)) hv
  calc _ ≤ D ^ (-β) * ((D ^ (-β))⁻¹ * m + D * ((Γ + 1) * v)) := by gcongr
    _ = m + D ^ (-β) * D * ((Γ + 1) * v) := by field_simp
    _ ≤ m + 1 * ((Γ + 1) * v) := by gcongr
    _ = _ := by rw [one_mul]

/-- **The local Hölder norm of a function which is cut off** at the scale of the blocks: for
`β ≤ 1` its norm on any set is at most `Γ + 2` times the norm of the function on the set `Y` off
which the cutoff function vanishes, if `Γ` bounds the transports in the windows. -/
theorem retainedTripleSetHolder_smul_le {ι : Type} [Finite ι] (hχ : IsBlockCutoff Y χ)
    (hw : ∀ y, 0 ≤ w y) (hβ : β ≤ 1) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ y : Bp S, ∀ x x' γ, x ∈ blockTilde y → x' ∈ blockTilde y → IsShortest x x' γ →
      ∀ Z : Mat, ‖Ad (V.hol γ) Z‖ ≤ Γ * ‖Z‖)
    (Y' : Set (Tor (ellT S.L S.mT))) (σ : ℝ) (f : ι → Site (SequenceAverages.N0 S) → Mat) :
    retainedTripleSetHolder Y' V w β σ (fun i x ↦ (χ x : ℂ) • f i x) ≤
      (Γ + 2) * retainedTripleSetHolder Y V w β σ f := by
  cases nonempty_fintype ι
  have hpos (y : Bp S) : 0 ≤ w y * (a0 S * aB S y) ^ (-σ) :=
    mul_nonneg (hw y) (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _)
  have hN : 0 ≤ retainedTripleSetHolder Y V w β σ f := Real.iSup_nonneg fun y ↦
    mul_nonneg (hpos y) (add_nonneg (Real.sSup_nonneg (by rintro _ ⟨i, x, -, rfl⟩; positivity))
      (Real.sSup_nonneg (by rintro _ ⟨i, x, x', γ, -, -, -, -, -, rfl⟩; positivity)))
  refine Real.iSup_le (fun y ↦ ?_) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_ciSup (Set.finite_range _).bddAbove y) (by positivity))
  dsimp only
  set j := S.toDomSeq.sc y.1
  set C : Set (Site (SequenceAverages.N0 S)) := {z | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ j}
  set v := sSup {t | ∃ i x, x ∈ C ∧ t = ‖f i x‖}
  set m := sSup {t | ∃ i x x' path, x ∈ C ∧ x' ∈ C ∧ x ≠ x' ∧ Blocks.d1 x x' ≤ S.L ^ j ∧
    IsShortest x x' path ∧ t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
      ‖Ad (V.hol path) (f i x') - f i x‖}
  have hv0 : 0 ≤ v := Real.sSup_nonneg (by rintro _ ⟨i, x, -, rfl⟩; positivity)
  have hm0 : 0 ≤ m := Real.sSup_nonneg (by
    rintro _ ⟨i, x, x', γ, -, -, -, -, -, rfl⟩; positivity)
  -- where `χ` does not vanish, the values and the differences are those of the norm on `Y`
  have hC {x} (hx : Blocks.dinf y.1 x < S.L ^ j) (h0 : χ x ≠ 0) : x ∈ C :=
    ⟨not_not.1 fun h ↦ h0 (hχ.eq_zero x h), hx⟩
  have hfv (i) {x} (hx : x ∈ C) : ‖f i x‖ ≤ v :=
    le_csSup ((Set.finite_range fun q : ι × _ ↦ ‖f q.1 q.2‖).subset (by
      rintro _ ⟨i, x, -, rfl⟩; exact ⟨(i, x), rfl⟩)).bddAbove ⟨i, x, hx, rfl⟩
  have hsup : ∀ i x, Blocks.dinf y.1 x < S.L ^ j → ‖(χ x : ℂ) • f i x‖ ≤ v := fun i x hx ↦ by
    rw [norm_smul, Complex.norm_of_nonneg (hχ.nonneg x)]
    by_cases h0 : χ x = 0
    · simpa [h0] using hv0
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one x)).trans (hfv i (hC hx h0))
  have hwin {z} (hz : Blocks.dinf y.1 z < S.L ^ j) : z ∈ blockTilde y := by
    rwa [Blocks.dinf_comm] at hz
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) _
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hpos y)
  calc _ ≤ v + (m + (Γ + 1) * v) := by
        refine add_le_add (Real.sSup_le ?_ hv0) (Real.sSup_le ?_ (by positivity))
        · rintro _ ⟨i, x, hx, rfl⟩
          exact hsup i x hx.2
        · rintro _ ⟨i, x, x', γ, hx, hx', hne, hd, hγ, rfl⟩
          exact rpow_mul_norm_Ad_smul_sub_smul_le (hχ.nonneg x') (hχ.le_one x') (hχ.nonneg x)
            (hχ.abs_sub_le y x (hwin hx.2) x' (hwin hx'.2))
            (div_pos (by exact_mod_cast d1_pos hne) hLj)
            ((div_le_one hLj).2 (by exact_mod_cast hd)) hβ hΓ0 hm0
            (hΓ y x x' γ (hwin hx.2) (hwin hx'.2) hγ _)
            (fun h ↦ hfv i (hC hx'.2 h)) (fun h ↦ hfv i (hC hx.2 h))
            (fun h' h ↦ le_csSup (tripleModulus_bdd Y V β f y)
              ⟨i, x, x', γ, hC hx.2 h, hC hx'.2 h', hne, hd, hγ, rfl⟩) hv0
    _ ≤ (Γ + 2) * (v + m) := by nlinarith [mul_nonneg hΓ0 hm0]

/-- The pointwise norm of a function which is cut off, on any set, is at most the norm of the
function on the set off which the cutoff function vanishes. -/
theorem retainedTripleSetValue_smul_le {ι : Type} [Finite ι] (hχ : IsBlockCutoff Y χ)
    (hw : ∀ y, 0 ≤ w y) (Y' : Set (Tor (ellT S.L S.mT))) (σ : ℝ)
    (f : ι → Site (SequenceAverages.N0 S) → Mat) :
    retainedTripleSetValue Y' w σ (fun i x ↦ (χ x : ℂ) • f i x) ≤
      retainedTripleSetValue Y w σ f := by
  have hc (x) : 0 ≤ landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) :=
    mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  have hN : 0 ≤ retainedTripleSetValue Y w σ f := Real.sSup_nonneg (by
    rintro _ ⟨i, x, -, rfl⟩; exact mul_nonneg (hc x) (norm_nonneg _))
  refine Real.sSup_le ?_ hN
  rintro _ ⟨i, x, -, rfl⟩
  rw [norm_smul, Complex.norm_of_nonneg (hχ.nonneg x)]
  by_cases h0 : S.ef x ∈ Y
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one x)) (hc x)).trans
      (le_csSup (Set.Finite.bddAbove ?_) ⟨i, x, h0, rfl⟩)
    refine (Set.finite_range fun q : ι × _ ↦
      landauSiteWeight w q.2 * vectorBlockSpacing S q.2 ^ (-σ) * ‖f q.1 q.2‖).subset ?_
    rintro _ ⟨i, x, -, rfl⟩
    exact ⟨(i, x), rfl⟩
  · simpa [hχ.eq_zero x h0] using hN

end Holder

/-! ### The source which is cut off -/

/-- **The source `χ𝔰 = (χK, χψ, χp)`** for a real function `χ` on the sites. -/
def sourceMul (χ : Site (SequenceAverages.N0 S) → ℝ)
    (𝔰 : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) :
    Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S) :=
  (fun i j x ↦ (χ x : ℂ) • 𝔰.1 i j x, fun x ↦ (χ x : ℂ) • 𝔰.2.1 x,
    fun i x ↦ (χ x : ℂ) • 𝔰.2.2 i x)

section Source

variable {Y : Set (Tor (ellT S.L S.mT))} {χ : Site (SequenceAverages.N0 S) → ℝ}
  {V : Config N (SequenceAverages.N0 S)} {w : Bp S → ℝ} {β Γ : ℝ}
  {𝔰 : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
    Form1 N (SequenceAverages.N0 S)}

/-- The source `χ𝔰` agrees with `𝔰` where `χ = 1`. -/
theorem sourceMul_eq_of_eq_one {x : Site (SequenceAverages.N0 S)} (hx : χ x = 1) :
    (∀ i j, (sourceMul χ 𝔰).1 i j x = 𝔰.1 i j x) ∧ (sourceMul χ 𝔰).2.1 x = 𝔰.2.1 x ∧
      ∀ i, (sourceMul χ 𝔰).2.2 i x = 𝔰.2.2 i x := by
  simp [sourceMul, hx]

/-- The source `χ𝔰` vanishes where `χ = 0`. -/
theorem sourceMul_eq_zero {x : Site (SequenceAverages.N0 S)} (hx : χ x = 0) :
    (∀ i j, (sourceMul χ 𝔰).1 i j x = 0) ∧ (sourceMul χ 𝔰).2.1 x = 0 ∧
      ∀ i, (sourceMul χ 𝔰).2.2 i x = 0 := by
  simp [sourceMul, hx]

/-- The source `χ𝔰` has values in `𝔤ᶜ` and an antisymmetric two-form if `𝔰` has. -/
theorem _root_.CoreLean.WalkLocal.RetainedTripleLieSource.sourceMul [NeZero N] {G : GaugeGroup N}
    (h : RetainedTripleLieSource G 𝔰) (χ : Site (SequenceAverages.N0 S) → ℝ) :
    RetainedTripleLieSource G (sourceMul χ 𝔰) :=
  ⟨fun i j x ↦ GaugeGroup.ofReal_smul_mem_lieC (h.1 i j x) _,
    fun i j x ↦ (congrArg _ (h.2.1 i j x)).trans (smul_neg _ _),
    fun x ↦ GaugeGroup.ofReal_smul_mem_lieC (h.2.2.1 x) _,
    fun i x ↦ GaugeGroup.ofReal_smul_mem_lieC (h.2.2.2 i x) _⟩

/-- **The norm of a source which is cut off** at the scale of the blocks: for `β ≤ 1` the norm of
`χ𝔰` on any set is at most `Γ + 2` times the norm of `𝔰` on the set off which `χ` vanishes. -/
theorem sourceNorm_sourceMul_le (hχ : IsBlockCutoff Y χ) (hw : ∀ y, 0 ≤ w y) (hβ : β ≤ 1)
    (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ y : Bp S, ∀ x x' γ, x ∈ blockTilde y → x' ∈ blockTilde y → IsShortest x x' γ →
      ∀ Z : Mat, ‖Ad (V.hol γ) Z‖ ≤ Γ * ‖Z‖)
    (Y' : Set (Tor (ellT S.L S.mT))) :
    retainedTripleSetSourceNorm Y' V w β (sourceMul χ 𝔰) ≤
      (Γ + 2) * retainedTripleSetSourceNorm Y V w β 𝔰 := by
  have hV : 0 ≤ retainedTripleSetValue Y w (-3) 𝔰.2.2 := Real.sSup_nonneg (by
    rintro _ ⟨i, x, -, rfl⟩
    exact mul_nonneg (mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _))
      (norm_nonneg _))
  unfold retainedTripleSetSourceNorm
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact retainedTripleSetHolder_smul_le hχ hw hβ hΓ0 hΓ Y' _ _
  · exact retainedTripleSetHolder_smul_le hχ hw hβ hΓ0 hΓ Y' _ _
  · exact (retainedTripleSetValue_smul_le hχ hw Y' _ _).trans
      (le_mul_of_one_le_left hV (by linarith))

end Source

end WalkFamilies

namespace WilsonLoop

open WalkFamilies

/-- **A source in divergence form, cut off at the scale of the step** (Supplement, the estimate of
`G̃` in `lem:two-run-parameter-operators`, with the norm of Core `def:operator-triple`): at a gauge
field on a sequence with the single layer `T^{(n)}`, for every set `Z` and every source `𝔰` there is
a source `𝔰'` which agrees with `𝔰` at the sites within `8a_n` of `Z`, vanishes off the enlargement
of `Z`, and satisfies `a_y³[𝔰']_y ≤ 9‖𝔰‖_{β,1}` at every point `y`, with the norm of `𝔰` on the
enlargement.  No condition on the curvature is needed, since the transports of a gauge field are
isometries. -/
theorem exists_cutoff_source [NeZero N] {G : GaugeGroup N} {n : ℕ} {β : ℝ} (hL : 3 ≤ S.L)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hΩ : S.Ω n = Set.univ) (hΩ' : S.Ω (n + 1) = ∅)
    {V : Config N (SequenceAverages.N0 S)} (hV : LatticeKappa.IsGField G V)
    (Z : Set (Tor (ellT S.L S.mT)))
    {𝔰 : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)} (h𝔰 : RetainedTripleLieSource G 𝔰) :
    ∃ 𝔰', RetainedTripleSetLieSource (G := G) (retainedTripleSetEnlargement Z) 𝔰' ∧
      (∀ x, (∃ z ∈ Z, dist (S.ef x) z ≤ 8 * sp S.L S.k n) →
        (∀ i j, 𝔰'.1 i j x = 𝔰.1 i j x) ∧ 𝔰'.2.1 x = 𝔰.2.1 x ∧ ∀ i, 𝔰'.2.2 i x = 𝔰.2.2 i x) ∧
      ∀ y : Bp S, vectorBlockSpacing S y.1 ^ 3 * (divKind β).blk V 𝔰' y ≤
        9 * retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) V (fun _ ↦ 1) β 𝔰 := by
  have hsc (x) : S.toDomSeq.sc x = n :=
    S.toDomSeq.sc_eq_of_mem_of_succ_eq_empty (show S.ef x ∈ S.Ω n from hΩ ▸ Set.mem_univ _)
      (show S.ef ⁻¹' S.Ω (n + 1) = ∅ by rw [hΩ', Set.preimage_empty])
  have hscale (z) : S.toContSeq.D.scale z = n :=
    DomainData.scale_eq _ (hsc 0 ▸ S.toDomSeq.sc_le 0) (by rw [D_Ω, hΩ]; trivial)
      (by rw [D_Ω, hΩ']; exact Set.notMem_empty z)
  obtain ⟨χ, hχ, hχ1⟩ := exists_isBlockCutoff hsc {t | ∃ z ∈ Z, dist t z ≤ 8 * sp S.L S.k n}
  -- the layer of the width `a_n` around the sites within `8a_n` of `Z` lies in the enlargement
  have hsub (x) (hx : S.ef x ∉ retainedTripleSetEnlargement Z) : χ x = 0 := by
    refine hχ.eq_zero x fun h ↦ hx ?_
    obtain ⟨t, ⟨z, hz, htz⟩, hxt⟩ := Metric.mem_thickening_iff.1 h
    refine ⟨z, hz, ?_⟩
    have ha : 0 < sp S.L S.k n := Lattices.sp_pos S.Lpos n
    have hL' : (3 : ℝ) ≤ S.L := by exact_mod_cast hL
    rw [hscale, SeqDom.sp_succ]
    nlinarith [dist_triangle (S.ef x) t z]
  have hχ' : IsBlockCutoff (retainedTripleSetEnlargement Z) χ :=
    ⟨hχ.nonneg, hχ.le_one, hsub, hχ.abs_sub_le⟩
  have hiso (γ) (X : Mat) : ‖Ad (V.hol γ) X‖ ≤ 1 * ‖X‖ := by
    rw [SmallPlaquettes.norm_Ad_unitary G (hV.hol_mem γ), one_mul]
  refine ⟨sourceMul χ 𝔰, ⟨h𝔰.sourceMul χ, fun x hx ↦ sourceMul_eq_zero (hsub x hx)⟩,
    fun x hx ↦ sourceMul_eq_of_eq_one (hχ1 x hx), fun y ↦ ?_⟩
  have h₁ := divBlock_le_sourceNorm Set.univ V hβ0 (fun _ ↦ one_pos) (sourceMul χ 𝔰)
    (fun x hx ↦ (hx trivial).elim) y (fun _ _ ↦ trivial) zero_le_one fun _ _ γ _ _ _ ↦ hiso γ
  have h₂ := sourceNorm_sourceMul_le (𝔰 := 𝔰) (w := fun _ ↦ 1) hχ' (fun _ ↦ zero_le_one) hβ1
    zero_le_one (fun _ _ _ γ _ _ _ ↦ hiso γ) Set.univ
  rw [one_mul] at h₁
  linarith

end WilsonLoop

end CoreLean

end
