module

public import CoreLean.WilsonLoop.Core.ParameterFieldReal
public import CoreLean.WilsonLoop.Core.TwoRunCloseProducts
public import CoreLean.WilsonLoop.Core.TwoRunWalkSetting
public import CoreLean.WilsonLoop.Core.WalkKindsAdjoint
import CoreLean.WilsonLoop.Core.AverageGaugeField
import CoreLean.WilsonLoop.Core.BlockMeanTransports
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.ParameterLineariseLocal
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.StraightLiftPerturbation
import CoreLean.WilsonLoop.Core.StraightLiftStar
import CoreLean.WilsonLoop.Core.TwoRunBlockNorms
import CoreLean.WilsonLoop.Core.TwoRunLiftComparison
import CoreLean.WilsonLoop.Core.TwoRunPlaquettesNear

/-!
# The real versions of close families

The real version of a family of walk terms is `𝒦^♯(q) = ½(𝒦(q) + \overline{𝒦(q̄)})` (Core
`lem:real-walk-families`(ii)).  If the families of two runs are close at corresponding real
quadruples, so are their real versions, with the same numbers: the maps `Π` between the two runs
commute with the adjoint where the plaquettes are small, and the block norms do not change under it.
At real parameters the operators with parameters of a family with real terms are real, also at a
quadruple whose configuration has values in `G` on `Y(σ)` only.

## Main statements

* `SeqDom.IsLocalShift.exists_maps_star`: the maps `Q₁` and `(Q^{(2)}₁, Q'₁, 𝓛ᵀ)` commute with the
  adjoint at a site with small plaquettes near it.
* `HasDefectBounds.realTerm`: the bounds of the defects of the real versions.
* `TwoRunWalkSetting.IsClose.real_data`, `TwoRunWalkSetting.IsClose.real_source`: **the real
  versions of close families are close**, for the data and for the sources in divergence form.
* `ParameterFamilies.IsReal.isRealAt`: **families with real terms have real operators** at real
  parameters.

## Implementation notes

* The average of a gauge field is unitary at every bond (`MultiscaleAverages.isGaugeField_Mcfg`), so
  the quadruple of run A equals its conjugate on the whole torus when its entries `(K, ψ, p)` are
  real.  No locality of the terms in the quadruple is used.
* The transports of `Q₁`, `Q'₁` and `𝓛ᵀ` are unitary where the plaquettes are small only.  So
  the terms of run B must vanish off the first cube, and for the sources those of run A must read
  the last cube: conditions (W1) of Core `def:walk-expansion`, which `HasDefectBounds` has for the
  difference of the terms and not for the terms.

## References

* Supplement `def:two-run-families`, `prop:two-run-families-second`, `def:two-run-step`(iii).
* Core `lem:real-walk-families`(ii), `def:walk-expansion`, `def:parameter-operators`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  LatticePaths RelativeAverage MultiscaleAverages SequenceOperators BlockHolonomies RetainedUnit
  Blocks WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The averages and the adjoint -/

namespace MultiscaleAverages

variable {h m k j : ℕ} {V : Config N (nn h m k j)}

/-- **The average of `2`-forms commutes with the conjugate transpose** at a gauge field (Supplement
`eq:two-form-average`). -/
theorem Q2step_star (hV : V.IsGaugeField) (F : Form2 N (nn h m k j)) :
    Q2step h m k j V (star F) = star (Q2step h m k j V F) := by
  funext μ ν y
  have hu (z) : IsU (RegularAverages.uG V (up h m k j y) h z) := hol_isU hV _
  simp only [Q2step_apply, meanTransport, Pi.star_apply, star_smul, star_sum, star_inv₀, star_pow,
    star_natCast, Matrix.star_eq_conjTranspose, SmallFieldDecay.Ad_conjTranspose (hu _)]

/-- **The block average of `0`-forms commutes with the conjugate transpose** where the mean
transports of a gauge field are defined (Core `eq:block-average`). -/
theorem QpStep_star (hV : V.IsGaugeField) {y : Site (nn h m k (j + 1))}
    (hg : GoodAt V (up h m k j y) h) (l : Form0 N (nn h m k j)) :
    QpStep h m k j V (star l) y = star (QpStep h m k j V l y) := by
  have hu (x) : IsU (trans V (up h m k j y) h x) := trans_unitary (G := unitaryGauge) hV hg x
  simp only [QpStep_apply, blockAvg, Pi.star_apply, star_smul, star_sum, star_inv₀, star_pow,
    star_natCast, Matrix.star_eq_conjTranspose, SmallFieldDecay.Ad_conjTranspose (hu _)]

/-- **The first average of a gauge field is a gauge field** (Supplement
`def:two-local-sequences`(iii)), with no condition on the plaquettes. -/
theorem isGaugeField_firstAverage {U : Config N (nn h m (k + 1) 0)} (hU : U.IsGaugeField) :
    (firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U).IsGaugeField := fun μ x ↦ by
  rw [firstAverage, Config.cast_apply_eq]
  exact isGaugeField_Mcfg hU μ _

end MultiscaleAverages

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (sh : A.IsLocalShift)

local notation "toA[" A "]" => nn_succ_succ (hS A) (SeqDom.mT A) (SeqDom.k A) 0

/-- **The average of a gauge field is a gauge field** on the finest lattice of run A (Supplement
`def:two-run-step`(ii)), with no condition on the plaquettes. -/
theorem isGaugeField_averageMap {U : Config N (SequenceAverages.N0 sh.fine)}
    (hU : U.IsGaugeField) : (sh.averageMap U).IsGaugeField := fun μ x ↦ by
  exact isGaugeField_firstAverage (h := hS A) (m := A.mT) (k := A.k) hU μ x

/-- **The maps `Π` between the two runs commute with the conjugate transpose** (Supplement
`def:two-run-families`, `lem:form-lift`(iv)) at a site of run A, for a gauge field with small
plaquettes within `6a₀` of it.  The threshold depends on `N` and `L` only. -/
theorem exists_maps_star (N L : ℕ) (hL : 7 ≤ L) :
    ∃ c > 0, ∀ {A : SeqDom} (sh : A.IsLocalShift), A.L = L →
      ∀ {U : Config N (SequenceAverages.N0 sh.fine)}, U.IsGaugeField →
      ∀ {x : Site (SequenceAverages.N0 A)},
        PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef x) ≤ 6 * a0 A} c →
        (∀ X μ, sh.fieldMap U (star X) μ x = star (sh.fieldMap U X μ x)) ∧
        ∀ s, (∀ μ ν, (sh.sourceMap U (star s)).1 μ ν x = star ((sh.sourceMap U s).1 μ ν x)) ∧
          (sh.sourceMap U (star s)).2.1 x = star ((sh.sourceMap U s).2.1 x) ∧
          ∀ μ, (sh.sourceMap U (star s)).2.2 μ x = star ((sh.sourceMap U s).2.2 μ x) := by
  obtain ⟨c₁, hc₁, hQ⟩ := exists_Qlin_star N ((L - 1) / 2)
  obtain ⟨c₂, hc₂, hT⟩ := exists_straightLiftT_star N ((L - 1) / 2)
  set d : ℝ := 4096 * Real.sqrt N * (2 * ((L - 1) / 2 : ℕ) + 1) ^ 2 with hd
  have hd₀ : 0 ≤ d := by positivity
  refine ⟨min (min c₁ c₂) (1 / (d + 1)), by positivity, ?_⟩
  rintro A sh rfl U hU x hP
  rw [show (A.L - 1) / 2 = hS A from rfl] at hQ hT hd
  obtain ⟨y, rfl⟩ := Site.cast_surjective toA[A] x
  have hLh : A.L = 2 * hS A + 1 := SequenceAverages.L_eq A
  have hn : 4 * hS A + 4 ≤ nn (hS A) A.mT (A.k + 1) 0 :=
    four_mul_add_four_le_nn_of_two_le (by omega) (by have := A.one_le_mT; omega)
  have hbox {r : ℕ} (hr : r ≤ 6 * (2 * hS A + 1)) {z : Site (SequenceAverages.N0 sh.fine)}
      (hz : dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ r) :
      dist (sh.fine.ef z) (A.ef (y.cast toA[A])) ≤ 6 * a0 A :=
    sh.dist_le_six_mul_a0 (hz.trans hr)
  have hg : GoodAt U (up (hS A) A.mT (A.k + 1) 0 y) (hS A) := by
    refine goodAt_of_plaqBoundHS hU (hP.mono ?_ (min_le_right _ _)) ?_
    · rintro _ ⟨v, hv, rfl⟩
      refine hbox (r := hS A) (by omega) (GridMaps.dinf_ofs_le (S := sh.fine) _ fun i ↦ ?_)
      have := hv i
      rw [abs_le]
      omega
    · rw [← hd, mul_one_div]
      exact (div_le_one (by positivity)).2 (by linarith)
  refine ⟨fun X μ ↦ ?_, fun s ↦ ⟨fun μ ν ↦ ?_, ?_, fun μ ↦ ?_⟩⟩
  · rw [fieldMap_apply_cast, fieldMap_apply_cast]
    refine hQ hU hn _ μ (hP.mono (fun z hz ↦ hbox (r := 3 * hS A + 1) (by omega)
      (LatticePaths.dinf_le_of_mem_boxR_of_bounds hz fun σ ↦ ?_))
      ((min_le_left _ _).trans (min_le_left _ _))) X
    simp only [RegularAverages.loD, RegularAverages.hiD]
    split_ifs <;> omega
  · rw [sourceMap_fst_apply_cast, sourceMap_fst_apply_cast]
    exact congrFun₃ (Q2step_star hU s.1) μ ν y
  · change sh.scalarMap U (star s.2.1) _ = star (sh.scalarMap U s.2.1 _)
    rw [scalarMap_apply_cast, scalarMap_apply_cast]
    exact QpStep_star hU hg _
  · change sh.formMap U (star s.2.2) μ _ = star (sh.formMap U s.2.2 μ _)
    rw [formMap_apply_cast, formMap_apply_cast]
    exact hT (m := A.mT) (k := A.k + 1) (j := 0) (Nat.succ_pos _) hn hU y
      (hP.mono (fun z hz ↦ hbox (r := 5 * (2 * hS A + 1)) (by omega) (mem_siteBox.1 hz))
        ((min_le_left _ _).trans (min_le_right _ _))) _ μ

/-- `Q₁` of a form which vanishes within `6a₀` of a site vanishes at the site (Core
`prop:relative-average`: the average reads the box of the bond). -/
theorem fieldMap_apply_eq_zero (U : Config N (SequenceAverages.N0 sh.fine))
    {X : Form1 N (SequenceAverages.N0 sh.fine)} {x : Site (SequenceAverages.N0 A)}
    (hX : ∀ z, dist (sh.fine.ef z) (A.ef x) ≤ 6 * a0 A → ∀ μ, X μ z = 0) (μ : Fin 4) :
    sh.fieldMap U X μ x = 0 := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective toA[A] x
  rw [fieldMap_apply_cast]
  refine Qstep_apply_eq_zero (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0) (Nat.succ_pos _) U
    fun ν z hz ↦ hX z (sh.dist_le_six_mul_a0 ?_) ν
  exact (dinf_le_of_inBoxB_up hz.1).trans (by omega)

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

/-! ### The real versions of close families -/

/-- **A quadruple with real entries at a gauge field is real** (Core `lem:real-walk-families`). -/
theorem IsRealSource.conj_eq {G : GaugeGroup N} {T : SeqDom} {Φ : Quad T N}
    (h : IsRealSource G Φ) (hU : Φ.U.IsGaugeField) : Φ.conj = Φ := by
  obtain ⟨U, K, ψ, p⟩ := Φ
  have hU' : conjCfg U = U := conjCfg_of_gauge (G := unitaryGauge) hU
  simp only [Quad.conj, hU', Quad.mk.injEq, true_and]
  exact ⟨funext fun μ ↦ funext fun ν ↦ funext fun x ↦ (h.K_mem μ ν x).1,
    funext fun x ↦ (h.ψ_mem x).1, funext fun μ ↦ funext fun x ↦ (h.p_mem μ x).1⟩

section Defect

variable {A : SeqDom} {sh : A.IsLocalShift} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {hM' : 12 ≤ sh.fine.L ^ sh.fine.mM} {hR' : 12 * sh.fine.L ≤ sh.fine.R}
  {ΩA : Set (Tor (ellT A.L A.mT))} {ΩB : Set (Tor (ellT sh.fine.L sh.fine.mT))}
  {hD : GridDirichlet A hM hR ΩA} {hD' : GridDirichlet sh.fine hM' hR' ΩB} {RW RW' : ℕ}
  {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℂ F₂] {IA IB : Type}

/-- **The bounds of the defects of the real versions** (Core `lem:real-walk-families`(ii), for the
differences of Supplement `def:two-run-families`): at real quadruples, if the maps `Π` commute with
the adjoints at the values of the terms, the defect of the real versions is `½(D f + (D f^*)^*)`. -/
theorem HasDefectBounds.realTerm {κ₁ : ObjKind (N := N) (S := sh.fine) F₁}
    {κ₁' : ObjKind (N := N) (S := A) E₁} {κ₂ : ObjKind (N := N) (S := A) E₂}
    {κ₂' : ObjKind (N := N) (S := sh.fine) F₂} {π₁ : F₁ → E₁} {π₂ : F₂ →ₗ[ℂ] E₂}
    {Y : Set (Tor (ellT A.L A.mT))} {ωA : IA → RWalk hD RW} {KA : IA → Quad A N → E₁ →L[ℂ] E₂}
    {ωB : IB → RWalk hD' RW'} {KB : IB → Quad sh.fine N → F₁ →L[ℂ] F₂} {ΦA : Quad A N}
    {ΦB : Quad sh.fine N} {p : ℤ} {B ε δ : ℝ} {e : IA ≃ IB} {b : IA → ℝ}
    (h : HasDefectBounds sh κ₁ κ₂ π₁ π₂ Y ωA KA ωB KB ΦA ΦB p B ε δ e b) (c₁ : κ₁.ConjStr)
    (c₁' : κ₁'.ConjStr) (c₂ : κ₂.ConjStr) (c₂' : κ₂'.ConjStr) (hκ₂ : κ₂.HasSeminormBlocks)
    (hA : ΦA.conj = ΦA) (hB : ΦB.conj = ΦB)
    (h₁ : ∀ ι, (ωB (e ι)).X ⊆ sh.fine.ef ⁻¹' Y → ∀ f,
      KA ι ΦA (c₁'.star (π₁ f)) = KA ι ΦA (π₁ (c₁.star f)))
    (h₂ : ∀ ι, (ωB (e ι)).X ⊆ sh.fine.ef ⁻¹' Y → ∀ f,
      π₂ (c₂'.star (KB (e ι) ΦB f)) = c₂.star (π₂ (KB (e ι) ΦB f))) :
    HasDefectBounds sh κ₁ κ₂ π₁ π₂ Y ωA (WalkFamilies.realTerm c₁' c₂ KA) ωB
      (WalkFamilies.realTerm c₁ c₂' KB) ΦA ΦB p B ε δ e b := by
  have hAU : conjCfg ΦA.U = ΦA.U := congrArg Quad.U hA
  have hBU : conjCfg ΦB.U = ΦB.U := congrArg Quad.U hB
  -- the defect of the real versions
  have hdef (ι) (hX : (ωB (e ι)).X ⊆ sh.fine.ef ⁻¹' Y) (f : F₁) :
      π₂ (WalkFamilies.realTerm c₁ c₂' KB (e ι) ΦB f) -
          WalkFamilies.realTerm c₁' c₂ KA ι ΦA (π₁ f) =
        (1 / 2 : ℂ) • ((π₂ (KB (e ι) ΦB f) - KA ι ΦA (π₁ f)) +
          c₂.star (π₂ (KB (e ι) ΦB (c₁.star f)) - KA ι ΦA (π₁ (c₁.star f)))) := by
    have hsub (u v : E₂) : c₂.star (u - v) = c₂.star u - c₂.star v := map_sub c₂.starL u v
    rw [realTerm_apply, realTerm_apply, hA, hB, h₁ ι hX, map_smul, map_add, h₂ ι hX, hsub]
    module
  have hblk (D : F₁ → E₂) (f : F₁) (y : Bp A) :
      κ₂.blk ΦA.U ((1 / 2 : ℂ) • (D f + c₂.star (D (c₁.star f)))) y ≤
        (1 / 2) * (κ₂.blk ΦA.U (D f) y + κ₂.blk ΦA.U (D (c₁.star f)) y) := by
    have hs := blk_star_conj c₂ ΦA.U (D (c₁.star f)) y
    rw [hAU] at hs
    rw [hκ₂.smul, ← hs]
    have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hn]
    exact mul_le_mul_of_nonneg_left (hκ₂.add_le _ _ _ _) (by norm_num)
  have hstar (f : F₁) (y') : κ₁.blk ΦB.U (c₁.star f) y' = κ₁.blk ΦB.U f y' := by
    have := c₁.blk_star ΦB.U f y'
    rwa [hBU] at this
  refine ⟨h.walk, h.nonneg, h.majorant, fun ι hX f f' hf ↦ ?_, fun ι hX f y hy ↦ ?_,
    fun ι hX f y z hz hy ↦ ?_⟩
  · rw [hdef ι hX, hdef ι hX, h.reads_last ι hX f f' hf,
      h.reads_last ι hX (c₁.star f) (c₁.star f') (by rw [c₁.rest_star, c₁.rest_star, hf])]
  · rw [hdef ι hX]
    refine le_antisymm ((hblk (fun f ↦ π₂ (KB (e ι) ΦB f) - KA ι ΦA (π₁ f)) f y).trans_eq ?_)
      (hκ₂.nonneg _ _ _)
    rw [h.vanishes_first ι hX f y hy, h.vanishes_first ι hX (c₁.star f) y hy, add_zero, mul_zero]
  · rw [hdef ι hX]
    refine (hblk (fun f ↦ π₂ (KB (e ι) ΦB f) - KA ι ΦA (π₁ f)) f y).trans ?_
    have h₃ := h.bound ι hX f y z hz hy
    have h₄ := h.bound ι hX (c₁.star f) y z hz hy
    simp only [hstar] at h₄
    linarith

end Defect

namespace TwoRunWalkSetting

variable [NeZero N] {G : GaugeGroup N} {W : TwoRunWalkSetting N} {L RW RX m₀ e₀ mM : ℕ}
  {β cc cE γ : ℝ}

omit [NeZero N] in
/-- `a₀ ≤ a_n`. -/
private theorem a0_le_sp (W : TwoRunWalkSetting N) : a0 W.A ≤ sp W.A.L W.A.k W.n :=
  (div_le_one (SeqDom.sp_pos W.A.Lpos W.n)).1 W.gain_le_one

omit [NeZero N] in
/-- `12 a_n ≤ M_w a_n`. -/
private theorem twelve_mul_sp_le_sM (W : TwoRunWalkSetting N) :
    12 * sp W.A.L W.A.k W.n ≤ sM W.A W.n :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast W.hM) (SeqDom.sp_pos W.A.Lpos W.n).le

/-- The quadruples of both runs are real if their entries are (Supplement
`def:two-run-step`(ii)). -/
private theorem IsAdmissible.conj_eq (hW : W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ)
    (hB : IsRealSource G W.Φ) (hA : IsRealSource G W.ΦA) :
    W.ΦA.conj = W.ΦA ∧ W.Φ.conj = W.Φ :=
  ⟨hA.conj_eq (W.sh.isGaugeField_averageMap hW.gauge.gauge), hB.conj_eq hW.gauge.gauge⟩

/-- **The maps `Π` commute with the adjoint near a cube of a walk in `Y`** (Supplement
`lem:two-run-one-cube`), for a small cube constant. -/
private theorem exists_maps_star_near (N : ℕ) [NeZero N] (L : ℕ) (hL : 7 ≤ L) :
    ∃ c > 0, ∀ {G : GaugeGroup N} {W : TwoRunWalkSetting N} {RW RX m₀ e₀ mM : ℕ}
      {β cc cE γ : ℝ}, 0 < cc → cc ≤ c → W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ →
      ∀ {q : DCube W.hD} {q' : DCube W.hD'}, IsSameCube W.sh q.1 q'.1 → ∀ {r : ℕ},
        enl q'.1 (r + 9) ⊆ W.sh.fine.ef ⁻¹' W.Y → ∀ {x}, x ∈ enl q.1 (r + 5) →
        (∀ X μ, W.sh.fieldMap W.Φ.U (star X) μ x = star (W.sh.fieldMap W.Φ.U X μ x)) ∧
        ∀ s, (∀ μ ν, (W.sh.sourceMap W.Φ.U (star s)).1 μ ν x =
            star ((W.sh.sourceMap W.Φ.U s).1 μ ν x)) ∧
          (W.sh.sourceMap W.Φ.U (star s)).2.1 x = star ((W.sh.sourceMap W.Φ.U s).2.1 x) ∧
          ∀ μ, (W.sh.sourceMap W.Φ.U (star s)).2.2 μ x =
            star ((W.sh.sourceMap W.Φ.U s).2.2 μ x) := by
  obtain ⟨c, hc, H⟩ := IsLocalShift.exists_maps_star N L hL
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨min (1 / (5120 * Real.sqrt N)) (c / 10), by positivity, ?_⟩
  intro G W RW RX m₀ e₀ mM β cc cE γ hcc₀ hcc hW q q' hq r hY x hx
  refine H W.sh hW.L_eq hW.gauge.gauge ((hW.plaqBoundHS_near (hcc.trans (min_le_left _ _)) hq hY
    hx).mono (Set.ofPred_subset_ofPred.2 fun z hz ↦ hz.trans ?_) ?_)
  · have h₁ := W.a0_le_sp
    have h₂ := W.twelve_mul_sp_le_sM
    have h₃ := a0_pos W.A
    linarith
  · have ha := a0_pos W.sh.fine
    have hle : a0 W.sh.fine ≤ sp W.A.L W.A.k W.n := by
      refine le_trans ?_ W.a0_le_sp
      rw [W.sh.a0_eq_mul_a0_fine]
      exact le_mul_of_one_le_left ha.le (by exact_mod_cast W.A.Lpos)
    have h₁ : (a0 W.sh.fine / sp W.A.L W.A.k W.n) ^ 2 ≤ 1 :=
      pow_le_one₀ (by have := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n; positivity)
        ((div_le_one (SeqDom.sp_pos W.A.Lpos W.n)).2 hle)
    have h₂ := hcc.trans (min_le_right _ _)
    exact (mul_le_of_le_one_right (by positivity) h₁).trans (by linarith)

/-- **A form of run B whose block norms vanish off `□̃^{r+4}` vanishes near the sites of run A off
`□̃^{r+5}`** (Core `def:block-bounds`, `def:walk-cubes`). -/
private theorem apply_eq_zero_of_blk {q : DCube W.hD} {q' : DCube W.hD'}
    (hq : IsSameCube W.sh q.1 q'.1) {r : ℕ} {b : ℝ}
    {X : Form1 N (SequenceAverages.N0 W.sh.fine)}
    (hX : ∀ z : Bp W.sh.fine, z.1 ∉ enl q'.1 (r + 4) → (fieldKind1 b).blk W.Φ.U X z = 0)
    {x : Site (SequenceAverages.N0 W.A)} (hx : x ∉ enl q.1 (r + 5))
    {z : Site (SequenceAverages.N0 W.sh.fine)}
    (hz : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 6 * a0 W.A) (μ : Fin 4) : X μ z = 0 := by
  have hzero : (fieldKind1 b).blk W.Φ.U X (blockPoint z) = 0 := by
    refine hX _ fun hmem ↦ hx ?_
    rw [hq.mem_enl_iff, W.torus.scale_eq q.2] at hmem
    change dist (W.A.ef x) (cubeC W.hM W.hR (q := q.1)) ≤ ((r + 5 : ℕ) + 1 : ℝ) * sM W.A q.1.1
    rw [W.torus.scale_eq q.2]
    have hb : dist (W.sh.fine.ef z) (W.sh.fine.ef (blockPoint z).1) ≤ sp W.A.L W.A.k W.n := by
      have h₁ := W.torus.isFull_fine.two_mul_dinf_blockPoint_lt z
      have h₂ : (dinf z (blockPoint z).1 : ℝ) ≤ (W.A.L : ℝ) ^ (W.n + 1) := by
        exact_mod_cast (show dinf z (blockPoint z).1 ≤ W.A.L ^ (W.n + 1) by
          have h₃ : W.sh.fine.L = W.A.L := rfl
          rw [h₃] at h₁
          omega)
      rw [dist_eq_norm, GridMaps.norm_ef_sub, ← W.A.sp_shift W.n]
      exact mul_le_mul_of_nonneg_right h₂ (a0_pos W.sh.fine).le
    have h₁ := W.a0_le_sp
    have h₂ := W.twelve_mul_sp_le_sM
    have h₃ := a0_pos W.A
    have h₄ := dist_triangle4 (W.A.ef x) (W.sh.fine.ef z) (W.sh.fine.ef (blockPoint z).1)
      (cubeC W.hM W.hR (q := q.1))
    rw [dist_comm (W.A.ef x) (W.sh.fine.ef z)] at h₄
    push_cast at hmem ⊢
    linarith
  have h := norm_le_retainedBlockNorm_field W.Φ.U b X (mem_blockOf_blockPoint z)
  rw [show retainedBlockNorm W.Φ.U b (.field 4) X (blockPoint z) = 0 from hzero, mul_zero] at h
  exact norm_le_zero_iff.1 ((norm_le_pi_norm (fun i ↦ X i z) μ).trans h)

/-- **`Q₁` commutes with the adjoint at the terms of run B**: near the first cube the plaquettes are
small, and elsewhere the term vanishes. -/
private theorem exists_fieldMap_star (N : ℕ) [NeZero N] (L : ℕ) (hL : 7 ≤ L) :
    ∃ c > 0, ∀ {G : GaugeGroup N} {W : TwoRunWalkSetting N} {RW RX m₀ e₀ mM : ℕ}
      {β cc cE γ : ℝ}, 0 < cc → cc ≤ c → W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ →
      ∀ {ω : RWalk W.hD RW} {ω' : RWalk W.hD' RW}, IsSameWalk W.sh ω ω' →
        ω'.X ⊆ W.sh.fine.ef ⁻¹' W.Y → ∀ {b : ℝ} {X : Form1 N (SequenceAverages.N0 W.sh.fine)},
        (∀ z : Bp W.sh.fine, z.1 ∉ enl ω'.first.1 (ω'.first.2 + 4) →
          (fieldKind1 b).blk W.Φ.U X z = 0) →
        W.sh.fieldMap W.Φ.U (star X) = star (W.sh.fieldMap W.Φ.U X) := by
  obtain ⟨c, hc, H⟩ := exists_maps_star_near N L hL
  refine ⟨c, hc, fun {G W RW RX m₀ e₀ mM β cc cE γ} hcc₀ hcc hW {ω ω'} hω hY {b X} hX ↦ ?_⟩
  have hmem : ω.first ∈ ω.cubes := List.head_mem ω.ne
  have hmem' : ω'.first ∈ ω'.cubes := List.head_mem ω'.ne
  let q : DCube W.hD := ⟨ω.first.1, (ω.mem _ hmem).1⟩
  let q' : DCube W.hD' := ⟨ω'.first.1, (ω'.mem _ hmem').1⟩
  have hq : IsSameCube W.sh q.1 q'.1 := hω.first
  funext μ x
  by_cases hx : x ∈ enl q.1 (ω'.first.2 + 5)
  · exact (H hcc₀ hcc hW hq ((enl_sub_X ω' hmem').trans hY) hx).1 X μ
  · have h₀ (z) (hz) (ν) := apply_eq_zero_of_blk hq hX hx (z := z) hz ν
    rw [Pi.star_apply, Pi.star_apply, W.sh.fieldMap_apply_eq_zero _ h₀, star_zero]
    exact W.sh.fieldMap_apply_eq_zero _ (fun z hz ν ↦ by
      rw [Pi.star_apply, Pi.star_apply, h₀ z hz ν, star_zero]) μ

/-- **The real versions of close families are close, on the data** (Core
`lem:real-walk-families`(ii), Supplement `prop:two-run-families-second`, `def:two-run-step`(iii)),
at a pair of quadruples with real entries, with the same numbers.  The terms of run B vanish off
their first cubes, as the terms of a walk family do (`IsWalkFamily.vanishes_first`). -/
theorem IsClose.real_data (hG : G.LieInput) (L : ℕ) (hL : 7 ≤ L) (RW RX : ℕ) :
    ∃ c > 0, ∀ (W : TwoRunWalkSetting N) (m₀ e₀ mM : ℕ) (β cc cE γ : ℝ), 0 < cc → cc ≤ c →
      W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ → IsRealSource G W.Φ → IsRealSource G W.ΦA →
      ∀ {IA IB : Type} {ωA : IA → RWalk W.hD RW} {ωB : IB → RWalk W.hD' RW}
        {KA : IA → Quad W.A N → (LBond W.A → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          Form1 N (SequenceAverages.N0 W.A)}
        {KB : IB → Quad W.sh.fine N → (LBond W.sh.fine → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          Form1 N (SequenceAverages.N0 W.sh.fine)} {C a δ : ℝ},
      (∀ i, (ωB i).X ⊆ W.sh.fine.ef ⁻¹' W.Y → ∀ f (z : Bp W.sh.fine),
        z.1 ∉ enl (ωB i).first.1 ((ωB i).first.2 + 4) →
          (fieldKind1 (upperExp β)).blk W.Φ.U (KB i W.Φ f) z = 0) →
      W.IsClose (dataKind W.sh.fine) (fieldKind1 β) (W.sh.rowMap W.torus.E_eq)
        (W.sh.fieldMap W.Φ.U) ωA KA ωB KB (-1) C a δ →
      W.IsClose (dataKind W.sh.fine) (fieldKind1 β) (W.sh.rowMap W.torus.E_eq)
        (W.sh.fieldMap W.Φ.U) ωA (realTerm (dataConj hG W.A) (formConj hG W.A β) KA) ωB
        (realTerm (dataConj hG W.sh.fine) (formConj hG W.sh.fine (upperExp β)) KB) (-1) C a δ := by
  obtain ⟨c, hc, H⟩ := exists_fieldMap_star N L hL
  refine ⟨c, hc, fun W m₀ e₀ mM β cc cE γ hcc₀ hcc hW hB hA IA IB ωA ωB KA KB C a δ hKB h ↦ ?_⟩
  obtain ⟨e, b, h⟩ := h
  obtain ⟨hA, hB⟩ := hW.conj_eq hB hA
  exact ⟨e, b, h.realTerm (dataConj hG W.sh.fine) (dataConj hG W.A) (formConj hG W.A β)
    (formConj hG W.sh.fine (upperExp β)) (fieldKind1_isBlockSeminorm β).hasSeminormBlocks hA hB
    (fun _ _ _ ↦ rfl) fun ι hX f ↦ H hcc₀ hcc hW (h.walk ι) hX (hKB (e ι) hX f)⟩

/-- **The real versions of close families are close, on the sources in divergence form** (Core
`lem:real-walk-families`(ii), Supplement `prop:two-run-families-second`, `def:two-run-step`(iii)),
at a pair of quadruples with real entries, with the same numbers.  The terms of run B vanish off
their first cubes and those of run A read their last cubes, as the terms of a walk family do
(`IsWalkFamily.vanishes_first`, `IsWalkFamily.reads_last`). -/
theorem IsClose.real_source (hG : G.LieInput) (L : ℕ) (hL : 7 ≤ L) (RW RX : ℕ) :
    ∃ c > 0, ∀ (W : TwoRunWalkSetting N) (m₀ e₀ mM : ℕ) (β cc cE γ : ℝ), 0 < cc → cc ≤ c →
      W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ → IsRealSource G W.Φ → IsRealSource G W.ΦA →
      ∀ {IA IB : Type} {ωA : IA → RWalk W.hD RW} {ωB : IB → RWalk W.hD' RW}
        {KA : IA → Quad W.A N → (Form2 N (SequenceAverages.N0 W.A) ×
          Form0 N (SequenceAverages.N0 W.A) × Form1 N (SequenceAverages.N0 W.A)) →L[ℂ]
          Form1 N (SequenceAverages.N0 W.A)}
        {KB : IB → Quad W.sh.fine N → (Form2 N (SequenceAverages.N0 W.sh.fine) ×
          Form0 N (SequenceAverages.N0 W.sh.fine) × Form1 N (SequenceAverages.N0 W.sh.fine)) →L[ℂ]
          Form1 N (SequenceAverages.N0 W.sh.fine)} {C a δ : ℝ},
      (∀ i, (ωA i).X ⊆ W.A.ef ⁻¹' W.Y → ∀ s, KA i W.ΦA s =
        KA i W.ΦA ((divKind β).rest (enl (ωA i).last.1 ((ωA i).last.2 + 4)) s)) →
      (∀ i, (ωB i).X ⊆ W.sh.fine.ef ⁻¹' W.Y → ∀ f (z : Bp W.sh.fine),
        z.1 ∉ enl (ωB i).first.1 ((ωB i).first.2 + 4) →
          (fieldKind1 (upperExp β)).blk W.Φ.U (KB i W.Φ f) z = 0) →
      W.IsClose (divKind (upperExp β)) (fieldKind1 β) (W.sh.sourceMap W.Φ.U)
        (W.sh.fieldMap W.Φ.U) ωA KA ωB KB 1 C a δ →
      W.IsClose (divKind (upperExp β)) (fieldKind1 β) (W.sh.sourceMap W.Φ.U)
        (W.sh.fieldMap W.Φ.U) ωA (realTerm (sourceConj hG W.A β) (formConj hG W.A β) KA) ωB
        (realTerm (sourceConj hG W.sh.fine (upperExp β)) (formConj hG W.sh.fine (upperExp β)) KB)
        1 C a δ := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_fieldMap_star N L hL
  obtain ⟨c₂, hc₂, H₂⟩ := exists_maps_star_near N L hL
  refine ⟨min c₁ c₂, by positivity,
    fun W m₀ e₀ mM β cc cE γ hcc₀ hcc hW hB hA IA IB ωA ωB KA KB C a δ hKA hKB h ↦ ?_⟩
  obtain ⟨hcc₁, hcc₂⟩ := le_min_iff.1 hcc
  obtain ⟨e, b, h⟩ := h
  obtain ⟨hA, hB⟩ := hW.conj_eq hB hA
  refine ⟨e, b, h.realTerm (sourceConj hG W.sh.fine (upperExp β)) (sourceConj hG W.A β)
    (formConj hG W.A β) (formConj hG W.sh.fine (upperExp β))
    (fieldKind1_isBlockSeminorm β).hasSeminormBlocks hA hB (fun ι hX s ↦ ?_)
    fun ι hX f ↦ H₁ hcc₀ hcc₁ hW (h.walk ι) hX (hKB (e ι) hX f)⟩
  have hXA : (ωA ι).X ⊆ W.A.ef ⁻¹' W.Y := (h.walk ι).X_subset hX
  rw [hKA ι hXA, hKA ι hXA (W.sh.sourceMap W.Φ.U _)]
  refine congrArg _ ?_
  have hmem : (ωA ι).last ∈ (ωA ι).cubes := List.getLast_mem (ωA ι).ne
  have hmem' : (ωB (e ι)).last ∈ (ωB (e ι)).cubes := List.getLast_mem (ωB (e ι)).ne
  have hnear {x} (hx : x ∈ enl (ωA ι).last.1 ((ωA ι).last.2 + 4)) :=
    (H₂ hcc₀ hcc₂ hW (q := ⟨_, ((ωA ι).mem _ hmem).1⟩) (q' := ⟨_, ((ωB (e ι)).mem _ hmem').1⟩)
      (h.walk ι).last.1 (r := (ωA ι).last.2)
      ((h.walk ι).last.2 ▸ (enl_sub_X (ωB (e ι)) hmem').trans hX)
      (enl_mono _ (Nat.le_succ _) hx)).2 s
  refine Prod.ext (funext fun μ ↦ funext fun ν ↦ funext fun x ↦ ?_)
    (Prod.ext (funext fun x ↦ ?_) (funext fun μ ↦ funext fun x ↦ ?_)) <;>
  simp only [divKind] <;> split_ifs with hx
  · exact ((hnear hx).1 μ ν).symm
  · rfl
  · exact (hnear hx).2.1.symm
  · rfl
  · exact ((hnear hx).2.2 μ).symm
  · rfl

end TwoRunWalkSetting

end WilsonLoop

/-! ### The operators with parameters -/

namespace WilsonLoop

open ParameterFamilies

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}

/-- **Families with real terms have real operators at real parameters** (Core
`lem:real-walk-families`(ii), Supplement `def:two-run-step`(iii)), at a quadruple with real entries
whose configuration has values in `G` on the bonds of `Y(σ)`: the operators read the configuration
there only (`ParameterFamilies.operators_congr`). -/
theorem ParameterFamilies.IsReal.isRealAt (hE : E.IsReal) (hW : E.HasWalkTerms)
    (hs : ∀ c ∈ σ, (s c).im = 0) (hΦ : IsRealSource G Φ)
    (hU : ∀ μ x, T.ef x ∈ ParameterFamilies.region T m n Yc σ →
      T.ef (x + unit _ μ) ∈ ParameterFamilies.region T m n Yc σ → Φ.U μ x ∈ G.carrier) :
    E.IsRealAt Yc σ s Φ := by
  classical
  -- continue the configuration by `1`
  let Y := YSigma (S := T) m n Yc σ
  let Φ' : Quad T N := { Φ with U := fun μ x ↦ if x ∈ Y ∧ x + unit _ μ ∈ Y then Φ.U μ x else 1 }
  have hU' : LatticeKappa.IsGField G Φ'.U := fun μ x ↦ by
    change (if x ∈ Y ∧ x + unit _ μ ∈ Y then Φ.U μ x else 1) ∈ G.carrier
    split_ifs with hx
    · exact hU μ x hx.1 hx.2
    · exact one_mem _
  have hΦ' : IsRealSource G Φ' := ⟨hΦ.K_mem, hΦ.K_skew, hΦ.ψ_mem, hΦ.p_mem⟩
  have hEq : Φ.EqOn Φ' Y :=
    ⟨fun _ _ ↦ rfl, fun μ x hx hx' ↦ ⟨(ite_eq_left ⟨hx, hx'⟩).symm, rfl⟩,
      fun _ _ _ _ _ _ _ ↦ rfl⟩
  have h := areTripleOpsReal (Yc := Yc) hE (hΦ'.conj_eq hU'.gauge) hs
  rw [← operators_congr hW hEq] at h
  exact ⟨h.H, h.H₀, h.green⟩

end WilsonLoop

end CoreLean
