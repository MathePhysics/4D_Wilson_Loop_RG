module

public import CoreLean.BlockExtensionFinal
public import CoreLean.MW2d
public import CoreLean.RetainedLandauOperatorsMovedPlaquettes
public import CoreLean.SFLocalityOps
public import CoreLean.UnitWalksStatement
public import CoreLean.WilsonLoop.Core.JoinedReal
public import CoreLean.WilsonLoop.Core.RemainderReal
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.MapStar

/-!
# The averages at the conjugate of a configuration

Core `lem:real-walk-families` relates the objects at a configuration `U` and at its conjugate
`Ū = (U^*)⁻¹`.  The averages `Q'(U)`, `Q(U)` and the quadratic part `𝖢^{(2)}(U)` of the constraints
are built from logarithms, which are defined near `1` only.  So they satisfy
`Q(Ū)A^* = (Q(U)A)^*` at regular configurations, such as those of Core `thm:walks`.

## Main definitions

* `WalkFamilies.HasConjugateAverages`: `Q'`, `Q` and `𝖢^{(2)}` at `Ū` are the conjugates of those
  at `U`.

## Main statements

* `WalkFamilies.WalkConfig.conjCfg`: the configurations of Core `thm:walks` are stable under
  `U ↦ Ū`, with the same constant.
* `WalkFamilies.exists_hasConjugateAverages`: the averages at these configurations commute with the
  conjugation.

## Implementation notes

**The proof** uses the holomorphy of the averages and not their definition.  Near the domain
`U = e^{iA}U₀`.  The field `F(z) = ½(A + A^*) + z(2i)⁻¹(A - A^*)` has `F(i) = A`, `F(-i) = A^*`, and
it is Hermitian for real `z`.  The averages at `e^{iF(z)}U₀` are holomorphic in `z` near the segment
from `-i` to `i`.  At real `z` the configuration is unitary and the averages commute with the
adjoint.  The identity theorem on the segment (`eq_on_segment`) gives the claim at `z = i`.

**The unitary group.**  The averages act on all matrix valued forms, not only on those with values
in `𝔤^c`.  So their reality is used for the gauge group `U(N)`, for which every matrix lies in
`𝔤^c`; a configuration which is regular for `G` is regular for `U(N)`.

**Locality.**  The averages read the configuration in the domain only, so that nothing is asked of
`U` elsewhere.

## References

* Core `lem:real-walk-families`, `thm:walks`, `def:operators`(i), `lem:average`(vi).
-/

@[expose] public section

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages SFBounds
  PairConcrete WalkLocal ConjAlgebra AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### Regular configurations -/

/-- A configuration which is regular for `G` is regular for the unitary group. -/
theorem Blocks.DomSeq.RegWide.unitaryGauge {n : ℕ} [NeZero n] {S : Blocks.DomSeq n}
    {G : GaugeGroup N} {m : ℕ} {U : Config N n} {α : ℝ} {R : Set (Site n)} {two : Bool}
    (h : S.RegWide G m U α R two) : S.RegWide RetainedUnit.unitaryGauge m U α R two := by
  intro j hj c s hc hR
  obtain ⟨u, A, hu, hA, h⟩ := h j hj c s hc hR
  exact ⟨u, A, fun z hz ↦ G.unitary _ (hu z hz), fun μ z hz hz' ↦
    ⟨RetainedUnit.herm_mem_lie_unitaryGauge (hA μ z hz hz').1.1, (hA μ z hz hz').2⟩, h⟩

section Regular

variable {S : SeqDom} {E : Set (Site (SequenceAverages.N0 S))}
  {U : Config N (SequenceAverages.N0 S)} {A B : Form1 N (SequenceAverages.N0 S)} {α β : ℝ}

/-- The bounds of a linear combination of two regular fields. -/
theorem WalkLocal.RegCovFieldOn.smul_add_smul (hA : RegCovFieldOn S E U A α)
    (hB : RegCovFieldOn S E U B β) (c d : ℂ) :
    RegCovFieldOn S E U (c • A + d • B) (‖c‖ * α + ‖d‖ * β) := by
  have key {r : ℝ} (hr : 0 ≤ r) {X Y : Mat} (hX : r * ‖X‖ ≤ α) (hY : r * ‖Y‖ ≤ β) :
      r * ‖c • X + d • Y‖ ≤ ‖c‖ * α + ‖d‖ * β := by
    have h := (norm_add_le (c • X) (d • Y)).trans_eq (by rw [norm_smul, norm_smul])
    linarith only [mul_le_mul_of_nonneg_left h hr, mul_le_mul_of_nonneg_left hX (norm_nonneg c),
      mul_le_mul_of_nonneg_left hY (norm_nonneg d)]
  refine ⟨fun i μ x h₁ h₂ h₃ ↦ key (by positivity) (hA.value i μ x h₁ h₂ h₃)
    (hB.value i μ x h₁ h₂ h₃), fun i μ ν x h₁ h₂ h₃ h₄ h₅ h₆ ↦ ?_⟩
  have e : Ad (U μ x) ((c • A + d • B) ν (x + unit _ μ)) - (c • A + d • B) ν x =
      c • (Ad (U μ x) (A ν (x + unit _ μ)) - A ν x) +
        d • (Ad (U μ x) (B ν (x + unit _ μ)) - B ν x) := by
    simp only [Pi.add_apply, Pi.smul_apply, Ad_add, Ad_smul, smul_sub]
    abel
  rw [e]
  exact key (by positivity) (hA.difference i μ ν x h₁ h₂ h₃ h₄ h₅ h₆)
    (hB.difference i μ ν x h₁ h₂ h₃ h₄ h₅ h₆)

/-- The adjoint of a regular field is regular with the same constant. -/
theorem WalkLocal.RegCovFieldOn.star (hA : RegCovFieldOn S E U A α)
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    RegCovFieldOn S E U (star A) α := by
  refine ⟨fun i μ x h₁ h₂ h₃ ↦ ?_, fun i μ ν x h₁ h₂ h₃ h₄ h₅ h₆ ↦ ?_⟩
  · rw [Pi.star_apply, Pi.star_apply, norm_star]
    exact hA.value i μ x h₁ h₂ h₃
  · have e : Ad (U μ x) ((Star.star A) ν (x + unit _ μ)) - (Star.star A) ν x =
        Star.star (Ad (U μ x) (A ν (x + unit _ μ)) - A ν x) := by
      rw [star_sub]
      exact congrArg (· - _) (SmallFieldDecay.Ad_conjTranspose (hU μ x) _).symm
    rw [e, norm_star]
    exact hA.difference i μ ν x h₁ h₂ h₃ h₄ h₅ h₆

end Regular

/-! ### The quadratic part of the constraints is local -/

section Local

variable {S : SeqDom} {U U' : Config N (SequenceAverages.N0 S)}
  {D : Set (Site (SequenceAverages.N0 S))}

/-- The cone of a layer bond of a scale `j ≥ 1` lies in a wide domain. -/
theorem SFBounds.coneB_layerBond (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hW : WideDom S D) (c : LBond S)
    (hc : 1 ≤ c.1.1) :
    SFLocality.ConeB (hS S) S.mT S.k (PD S D) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) := by
  obtain ⟨⟨j, t, κ⟩, hjk, ht, hend, hn₁, hn₂⟩ := c
  obtain ⟨y, rfl⟩ : t ∈ range (Lattices.emb (N := SequenceAverages.N0 S) S.L S.k S.mT) := by
    rw [range_emb S.Lpos (SequenceAverages.N0_eq S)]
    exact T_zero_of_mem S ht
  refine coneB_QB S hRM hn (fun x hx ↦ hW x x hx (by rw [dinf_self'']; omega)) hW ?_ hc
  simp only [QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and]
  refine ⟨⟨Nat.lt_succ_of_le hjk, trivial⟩, (inLat_iff S.Lpos (SequenceAverages.N0_eq S) y).2 ht,
    ht, ?_, hn₁, ?_⟩ <;> rw [bend_eq_step] <;> assumption

/-- **`𝖢^{(2)}(U)` is local**: it reads the configuration on the bonds of a wide domain only
(`SFBounds.Qseq_local'` for the averages). -/
theorem PairConcrete.C2_local (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hW : WideDom S D)
    (hU : ∀ μ x, x ∈ D → x + unit _ μ ∈ D → U μ x = U' μ x) :
    PairConcrete.C2 S (fun _ ↦ True) logM U = C2 S (fun _ ↦ True) logM U' := by
  refine LinearMap.ext fun A ↦ LinearMap.ext fun B ↦ funext fun c ↦ ?_
  rcases Nat.eq_zero_or_pos c.1.1 with hc | hc
  · obtain ⟨⟨j, t, κ⟩, h⟩ := c
    subst hc
    rfl
  · exact WalkFamilies.C2_cone_local hn U U' c (SFLocality.ConeB_mono
      (fun μ x hx ↦ hU μ x hx.1 hx.2) _ _ _ (coneB_layerBond hRM hn hW c hc)) A B

end Local

namespace WalkFamilies

variable {S : SeqDom} {G : GaugeGroup N} {ΩD : Set (Tor (ellT S.L S.mT))}
  {U U' U₀ : Config N (SequenceAverages.N0 S)} {a : ℝ}

/-- **The configurations of Core `thm:walks` are stable under the conjugation** `Ū = (U^*)⁻¹`, with
the same constant: `e^{iA}U₀` goes to `e^{iA^*}U₀`. -/
theorem WalkConfig.conjCfg (h : WalkConfig G S ΩD a U) : WalkConfig G S ΩD a (conjCfg U) := by
  obtain ⟨U₀, α₀, A, α₁, hα₀, hU₀, hreg, hA, hα₁, hAr, hU, ha, hGc⟩ := h
  refine ⟨U₀, α₀, star A, α₁, hα₀, hU₀, hreg,
    fun μ x hx ↦ GaugeGroup.conjTranspose_mem_lieC (hA μ x hx), hα₁,
    hAr.star fun μ x ↦ G.unitary _ (hU₀ μ x), fun μ x hx ↦ ?_, ha,
    fun μ x ↦ conjU_mem_complexified (hGc μ x)⟩
  change conjU (U μ x) = _
  rw [hU μ x hx, conjU_mul, conjU_expU, conjU_of_unitary (G.unitary _ (hU₀ μ x))]
  rfl

/-- **The averages at `Ū` are the conjugates of those at `U`**: `Q'(Ū)λ^* = (Q'(U)λ)^*`,
`Q(Ū)A^* = (Q(U)A)^*`, and `𝖢^{(2)}(Ū)(A^*, B^*) = (𝖢^{(2)}(U)(A, B))^*` (Core
`lem:real-walk-families`, for the averages). -/
@[mk_iff]
structure HasConjugateAverages (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) : Prop where
  scalar : ∀ l, Qpseq S (fun _ ↦ True) logM (conjCfg U) (star l) =
    star (Qpseq S (fun _ ↦ True) logM U l)
  form : ∀ A, Qseq S (fun _ ↦ True) logM (conjCfg U) (star A) =
    star (Qseq S (fun _ ↦ True) logM U A)
  quadratic : ∀ A B, PairConcrete.C2 S (fun _ ↦ True) logM (conjCfg U) (star A) (star B) =
    star (PairConcrete.C2 S (fun _ ↦ True) logM U A B)

/-- The condition reads the configuration in a wide domain only. -/
theorem HasConjugateAverages.congr {D : Set (Site (SequenceAverages.N0 S))}
    (h : HasConjugateAverages S U)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hW : WideDom S D)
    (hU : ∀ μ x, x ∈ D → U μ x = U' μ x) : HasConjugateAverages S U' := by
  have hD (x) (hx : S.ef x ∈ S.Ω 1) : x ∈ D := hW x x hx (by rw [dinf_self'']; omega)
  have h₁ μ x (hx : x ∈ D) (_ : x + unit _ μ ∈ D) : U μ x = U' μ x := hU μ x hx
  have h₂ μ x (hx : x ∈ D) (_ : x + unit _ μ ∈ D) : WalkFamilies.conjCfg U μ x =
      WalkFamilies.conjCfg U' μ x := congrArg conjU (hU μ x hx)
  obtain ⟨hs, hf, hq⟩ := h
  rw [Qpseq_local' hRM hn hD hW h₁, Qpseq_local' hRM hn hD hW h₂] at hs
  rw [Qseq_local' hRM hn hD hW h₁, Qseq_local' hRM hn hD hW h₂] at hf
  rw [C2_local hRM hn hW h₁, C2_local hRM hn hW h₂] at hq
  exact ⟨hs, hf, hq⟩

/-! ### The segment from `A^*` to `A` -/

/-- The field `F(z) = ½(A + A^*) + z(2i)⁻¹(A - A^*)`, with `F(i) = A` and `F(-i) = A^*`. -/
def conjSegment (A : Form1 N (SequenceAverages.N0 S)) (z : ℂ) : Form1 N (SequenceAverages.N0 S) :=
  ((1 - Complex.I * z) / 2) • A + ((1 + Complex.I * z) / 2) • star A

section Segment

variable (A : Form1 N (SequenceAverages.N0 S))

theorem conjSegment_I : conjSegment A Complex.I = A := by
  simp [conjSegment, one_add_one_eq_two]

theorem conjSegment_neg_I : conjSegment A (-Complex.I) = star A := by
  simp [conjSegment, one_add_one_eq_two]

/-- The field is Hermitian at the real parameters. -/
theorem star_conjSegment (r : ℝ) : star (conjSegment A r) = conjSegment A r := by
  simp only [conjSegment, star_add, star_smul, star_star, star_div₀, star_sub, star_one, star_mul',
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
  rw [add_comm]
  congr 2 <;> ring

theorem analyticAt_conjSegment (z : ℂ) : AnalyticAt ℂ (conjSegment A) z := by
  unfold conjSegment
  fun_prop

variable {A} {E : Set (Site (SequenceAverages.N0 S))} {α : ℝ}

/-- The field is regular on the unit disc. -/
theorem regCovFieldOn_conjSegment (hα : 0 ≤ α) (hA : RegCovFieldOn S E U₀ A α)
    (hU₀ : LatticeKappa.IsGField G U₀) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    RegCovFieldOn S E U₀ (conjSegment A z) (2 * α) := by
  have hIz : ‖Complex.I * z‖ ≤ 1 := by rwa [norm_mul, Complex.norm_I, one_mul]
  have h₁ : ‖(1 - Complex.I * z) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
    linarith only [norm_sub_le 1 (Complex.I * z), hIz, norm_one (α := ℂ)]
  have h₂ : ‖(1 + Complex.I * z) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
    linarith only [norm_add_le 1 (Complex.I * z), hIz, norm_one (α := ℂ)]
  refine RegCovFieldOn.mono' (hA.smul_add_smul (hA.star fun μ x ↦ G.unitary _ (hU₀ μ x)) _ _) ?_
  linarith only [mul_le_mul_of_nonneg_right h₁ hα, mul_le_mul_of_nonneg_right h₂ hα]

/-- **The identity theorem between `-i` and `i`**: if `f` and `g` are holomorphic at the segment
from `-i` to `i` and `g = f^*` at the real parameters near `0`, then `g(-i) = f(i)^*`. -/
theorem apply_neg_I_eq_star [NeZero N] {f g : ℂ → Mat}
    (hf : ∀ y ∈ Icc (-1 : ℝ) 1, AnalyticAt ℂ f (y * Complex.I))
    (hg : ∀ y ∈ Icc (-1 : ℝ) 1, AnalyticAt ℂ g (y * Complex.I))
    (h : ∀ᶠ r : ℝ in 𝓝 0, g r = star (f r)) : g (-Complex.I) = star (f Complex.I) := by
  have hs (y : ℝ) : star ((y : ℂ) * Complex.I) = ((-y : ℝ) : ℂ) * Complex.I := by simp
  have hf' y (hy : y ∈ Icc (-1 : ℝ) 1) :
      AnalyticAt ℂ (fun z ↦ star (f (star z))) (y * Complex.I) := by
    have h := WilsonLoop.analyticAt_star_star (hf (-y) ⟨neg_le_neg hy.2, neg_le.1 hy.1⟩)
    rwa [hs, neg_neg] at h
  have h := WilsonLoop.eq_on_segment hg hf' (h.mono fun r hr ↦ by simpa using hr)
    (y := -1) (by norm_num)
  simpa using h

end Segment

/-! ### The averages at the configurations of the walks -/

/-- The configurations `e^{iF(z)}U₀` between `e^{iA^*}U₀` and `e^{iA}U₀`, with the field restricted
to the neighbourhood of a domain. -/
def conjPath (D : Set (Site (SequenceAverages.N0 S))) (U₀ : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (z : ℂ) : Config N (SequenceAverages.N0 S) :=
  moveC U₀ (truncD S D (conjSegment A z))

section Path

variable {D : Set (Site (SequenceAverages.N0 S))} {A : Form1 N (SequenceAverages.N0 S)}

theorem conjPath_neg_I (hU₀ : LatticeKappa.IsGField G U₀) :
    conjPath D U₀ A (-Complex.I) = WalkFamilies.conjCfg (conjPath D U₀ A Complex.I) := by
  have h : truncD S D (star A) = fun μ x ↦ (truncD S D A μ x)ᴴ := by
    funext μ x
    by_cases hx : x ∈ nearD S D
    · rw [truncD_of_mem hx, truncD_of_mem hx]
      rfl
    · rw [truncD_of_not_mem hx, truncD_of_not_mem hx, Matrix.conjTranspose_zero]
  rw [conjCfg_eq, conjPath, conjPath, conjC_moveC, conjSegment_neg_I, conjSegment_I, h,
    ← conjCfg_eq, conjCfg_of_gauge hU₀]

/-- At the real parameters the configurations are unitary. -/
theorem isGField_conjPath (hU₀ : LatticeKappa.IsGField G U₀) (r : ℝ) :
    LatticeKappa.IsGField RetainedUnit.unitaryGauge (conjPath D U₀ A r) := fun μ x ↦
  mul_mem (GaugeGroup.expU_I_smul_mem (truncD_lie (fun μ x ↦ RetainedUnit.herm_mem_lie_unitaryGauge
    (congrFun (congrFun (star_conjSegment A r) μ) x)) μ x)) (G.unitary _ (hU₀ μ x))

end Path

/-- **The averages of a unitary configuration commute with the adjoint**, if they are real for the
gauge group `U(N)`: the transports of `Q'` are unitary, and `Q` and `𝖢^{(2)}` map Hermitian forms to
Hermitian data. -/
theorem hasConjugateAverages_of_unitary (hU : conjCfg U = U)
    (hW : ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, ∀ x,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hQ : ∀ A, star A = A → star (Qseq S (fun _ ↦ True) logM U A) = Qseq S (fun _ ↦ True) logM U A)
    (hC : ∀ A B, star A = A → star B = B → star (PairConcrete.C2 S (fun _ ↦ True) logM U A B) =
      PairConcrete.C2 S (fun _ ↦ True) logM U A B) : HasConjugateAverages S U := by
  have hC' A (hA : star A = A) (B) : PairConcrete.C2 S (fun _ ↦ True) logM U A (star B) =
      star (PairConcrete.C2 S (fun _ ↦ True) logM U A B) :=
    LinearMap.map_star_of_isSelfAdjoint _ (hC A · hA) B
  refine ⟨fun l ↦ funext fun b ↦ ?_, fun A ↦ ?_, fun A B ↦ ?_⟩ <;> rw [hU]
  · obtain ⟨hb, -⟩ := ptOfBP_spec S b
    rw [Pi.star_apply, Qpseq_eq, Qpseq_eq, SmallFieldDecay.avgW, SmallFieldDecay.avgW, star_smul,
      star_sum, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    exact congrArg _ (Finset.sum_congr rfl fun o _ ↦
      (SmallFieldDecay.Ad_conjTranspose (hW _ hb _) _).symm)
  · exact LinearMap.map_star_of_isSelfAdjoint _ hQ A
  · have h₁ : star (realPart A : Form1 N (SequenceAverages.N0 S)) = realPart A := (realPart A).2
    have h₂ : star (imaginaryPart A : Form1 N (SequenceAverages.N0 S)) = imaginaryPart A :=
      (imaginaryPart A).2
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart A]
    conv_rhs => rw [← realPart_add_I_smul_imaginaryPart A]
    simp only [star_add, star_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      h₁, h₂, hC' _ h₁, hC' _ h₂]

/-- **The identity theorem for the averages**: along a family `V` of configurations at which the
averages are holomorphic, with `V(-i)` the conjugate of `V(i)`, and with unitary values and averages
which commute with the adjoint at the real parameters near `0`, the averages at `V(i)` commute with
the conjugation. -/
theorem hasConjugateAverages_of_analyticAt [NeZero N] {V : ℂ → Config N (SequenceAverages.N0 S)}
    (hV : V (-Complex.I) = conjCfg (V Complex.I))
    (hQ' : ∀ z, ‖z‖ ≤ 1 → ∀ l b, AnalyticAt ℂ (fun z ↦ Qpseq S (fun _ ↦ True) logM (V z) l b) z)
    (hQ : ∀ z, ‖z‖ ≤ 1 → ∀ A c, AnalyticAt ℂ (fun z ↦ Qseq S (fun _ ↦ True) logM (V z) A c) z)
    (hC : ∀ z, ‖z‖ ≤ 1 → ∀ A B c,
      AnalyticAt ℂ (fun z ↦ PairConcrete.C2 S (fun _ ↦ True) logM (V z) A B c) z)
    (hr : ∀ᶠ r : ℝ in 𝓝 0, conjCfg (V r) = V r ∧ HasConjugateAverages S (V r)) :
    HasConjugateAverages S (V Complex.I) := by
  have hI y (hy : y ∈ Icc (-1 : ℝ) 1) : ‖(y : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 hy
  rw [hasConjugateAverages_iff, ← hV]
  refine ⟨fun l ↦ funext fun b ↦ ?_, fun A ↦ funext fun c ↦ ?_, fun A B ↦ funext fun c ↦ ?_⟩
  · refine apply_neg_I_eq_star (fun y hy ↦ hQ' _ (hI y hy) l b) (fun y hy ↦ hQ' _ (hI y hy) _ b)
      (hr.mono fun r h ↦ ?_)
    have h' := h.2.scalar l
    rw [h.1] at h'
    exact congrFun h' b
  · refine apply_neg_I_eq_star (fun y hy ↦ hQ _ (hI y hy) A c) (fun y hy ↦ hQ _ (hI y hy) _ c)
      (hr.mono fun r h ↦ ?_)
    have h' := h.2.form A
    rw [h.1] at h'
    exact congrFun h' c
  · refine apply_neg_I_eq_star (fun y hy ↦ hC _ (hI y hy) A B c)
      (fun y hy ↦ hC _ (hI y hy) _ _ c) (hr.mono fun r h ↦ ?_)
    have h' := h.2.quadratic A B
    rw [h.1] at h'
    exact congrFun h' c

/-- **The averages at the configurations of Core `thm:walks` commute with the conjugation**: there
is a number `a`, depending on `L` and `G` only, such that `Q'`, `Q` and `𝖢^{(2)}` at `Ū` are the
conjugates of those at `U`, for every configuration `U` of `thm:walks` with the constant `a`. -/
theorem exists_hasConjugateAverages [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mT → 21 * S.L ≤ S.R →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, S.IsWide ΩD →
      ∀ U : Config N (SequenceAverages.N0 S), WalkConfig G S ΩD a U →
        HasConjugateAverages S U := by
  obtain ⟨a₁, ha₁, hW⟩ := Wf_analyticAt_and_good_of_wide_regular G hGc hconn L hL
  obtain ⟨a₂, ha₂, hQ⟩ :=
    BlockFormDirichlet.LayerBump.Qseq_analyticAt_and_good_of_wide_regular G hGc L hL
  obtain ⟨a₃, ha₃, hC⟩ := C2_background_analyticAt_of_wide_regular G hGc L hL
  obtain ⟨a₄, ha₄, hR⟩ := retained_landau_moved_real_geometry (N := N) RetainedUnit.unitaryGauge
    RetainedUnit.unitaryGauge_isClosed
    (GaugeGroup.lieInput_of_isClosed RetainedUnit.unitaryGauge_isClosed) L hL
  obtain ⟨a, ha, h₁, h₂, h₃, h₄⟩ : ∃ a > 0, a ≤ a₁ ∧ a ≤ a₂ ∧ a ≤ a₃ ∧ a ≤ a₄ :=
    ⟨min (min a₁ a₂) (min a₃ a₄), by positivity, by simp, by simp, by simp, by simp⟩
  refine ⟨a / 2, half_pos ha, fun S hSL hmT hSR ΩD hΩ U hU ↦ ?_⟩
  obtain ⟨U₀, α₀, A, α₁, hα₀, hU₀, hreg, hA, hα₁, hAr, hUA, hsmall, -⟩ := hU
  have hD : WideDom S (S.ef ⁻¹' ΩD) := retainedFluctuation_wideDom_of_isWide hΩ
  have hn := nn_ge_of S S.three_le_L hmT
  have hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * S.L ≤ S.R by omega).trans
      (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hα : 0 ≤ 2 * α₁ := by positivity
  have hs : (S.L : ℝ) ^ S.mM * α₀ + 2 * α₁ ≤ a := by
    have : 0 ≤ (S.L : ℝ) ^ S.mM * α₀ := by positivity
    linarith only [hsmall, this]
  have hG := GaugeGroup.lieInput_of_isClosed hGc
  have hF z (hz : ‖z‖ ≤ 1) := regCovFieldOn_conjSegment hα₁ hAr hU₀ hz
  have hFc z μ x (hx : x ∈ nearD S (S.ef ⁻¹' ΩD)) : conjSegment A z μ x ∈ G.lieC :=
    (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem _ (hA μ x hx))
      ((G.lieCSubmodule hG).smul_mem _ (GaugeGroup.conjTranspose_mem_lieC (hA μ x hx)))
  have hgood (z : ℂ) (hz : ‖z‖ ≤ 1) :=
    hQ S hSL hSR hn hD U₀ α₀ hα₀ hU₀ hreg _ _ hα (hF z hz) (hs.trans h₂)
  -- the configuration is the end of the path at `z = i` near the domain
  refine (hasConjugateAverages_of_analyticAt (V := conjPath (S.ef ⁻¹' ΩD) U₀ A)
    (conjPath_neg_I hU₀) (fun z hz l b ↦ ?_) (fun z hz B c ↦ ?_) (fun z hz B B' c ↦ ?_) ?_).congr
    hRM hn hD fun μ x hx ↦ ?_
  · -- `Q'` is holomorphic, since its transports are
    obtain ⟨hb, -⟩ := ptOfBP_spec S b
    have h := (((hW S hSL hSR hn hD U₀ α₀ hα₀ hU₀ hreg _ (hFc z) _ hα (hF z hz)
      (hs.trans h₁)).2 _ hb).2.1)
    simp only [Qpseq_eq, SmallFieldDecay.avgW]
    exact (Finset.analyticAt_fun_sum _ fun o _ ↦ SFBounds.Ad_analyticAt
      ((h _).comp (analyticAt_conjSegment A z)) analyticAt_const).fun_const_smul
  · exact analyticAt_pi_iff.1 (((hgood z hz).2 B).comp (analyticAt_conjSegment A z)) c
  · exact (hC S hSL hSR hn hD U₀ α₀ hα₀ hU₀ hreg _ _ hα (hF z hz) (hs.trans h₃) B B' c).comp
      (analyticAt_conjSegment A z)
  · -- at the real parameters the configuration and its averages are real for `U(N)`
    filter_upwards [Icc_mem_nhds (neg_lt_zero.2 one_pos) one_pos] with r hr
    have hr : ‖(r : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.2 hr
    have hV := isGField_conjPath (D := S.ef ⁻¹' ΩD) (A := A) hU₀ r
    obtain ⟨hWr, hQr, hCr⟩ := hR S hSL hSR hn hD U₀ α₀ hα₀ (fun μ x ↦ G.unitary _ (hU₀ μ x))
      hreg.unitaryGauge _ _ hα (hF r hr) (hs.trans h₄) hV
    have herm {B : Form1 N (SequenceAverages.N0 S)} (hB : star B = B) μ x :
        B μ x ∈ (RetainedUnit.unitaryGauge (N := N)).lie :=
      RetainedUnit.herm_mem_lie_unitaryGauge (congrFun (congrFun hB μ) x)
    exact ⟨conjCfg_of_gauge hV, hasConjugateAverages_of_unitary (conjCfg_of_gauge hV) hWr
      (fun B hB ↦ funext fun c ↦ (hQr B (herm hB) c).1)
      fun B B' hB hB' ↦ funext fun c ↦
        ((hCr c ((hgood r hr).1 c)).2 B B' (herm hB) (herm hB') ).1⟩
  · have hx' := mem_nearD_of_mem hx
    rw [hUA μ x hx', conjPath, conjSegment_I]
    change expU (Complex.I • truncD S _ A μ x) * U₀ μ x = _
    rw [truncD_of_mem hx']

end WalkFamilies

end CoreLean

end
