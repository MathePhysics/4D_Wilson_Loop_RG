module

public import CoreLean.LAChartGaugeFacts
public import CoreLean.LAFourthConcrete4
public import CoreLean.LAChartLie

@[expose] public section

/-! # The constants of `prop:localised-action`, chosen once

BALABAN_CORE.tex, `prop:localised-action`: the statement holds for `M(α'₀ + α'₁)` and `g‖A‖` small, with constants of
`lem:layer-pair` (`c_dl`, `C_dl`), of `lem:domain-pair-admissible`, of the fourth term (`VpairQ_fourth_concrete4`), and
of the charts (`chart_lieC`, `chart_gauge_facts`). The function of the pair is formed with the gauges of the cubes of the
step, whose field bounds are `2C_dl(α'₀ + α'₁)` and `C_dlα'₁`; so the holomorphy, the independence, and the invariance of
(ii) are statements about one function only if they are proved with one choice of these constants. The constants are
chosen here (`Classical.choose`) from the results which provide them, and the lemmata of (ii) are stated with them.
* `LAc.cdl`, `LAc.Cdl` (`layerPair_ItoV_R`), `LAc.cdl₂`, `LAc.Cdl₂`, `LAc.c5`, `LAc.B2`, `LAc.ϱs`, `LAc.Cj`
  (`domain_pair_admissible`), `LAc.c₀`, `LAc.a`, `LAc.Cct`, `LAc.cr`, `LAc.Cbr`, `LAc.cd`, `LAc.Cbd`
  (`VpairQ_fourth_concrete4`), `LAc.cG` (`chart_lieC`), `LAc.ctG` (`chart_gauge_facts`).
* `LAc.chN_k`, `LAc.choose1'`, `LAc.choose2'`, `LAc.choose6'`, `LAc.choose7'`: the chosen witnesses of an `N`-fold
  existence statement, and the statement at variables equal to them. -/

noncomputable section

namespace CoreLean
namespace RetainedUnit
namespace LAc

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : Lattices.SeqDom)
  (hR₀ : 28 ≤ R₀.L) (hL11 : 11 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ)
  (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM)

/-- The 1-th chosen witness of a 1-fold existence statement. -/
def ch1_1 {P : ℝ → Prop} (h : ∃ a, P a) : ℝ := Classical.choose (h)

/-- **The chosen witnesses of a 1-fold existence statement, at variables equal to them.** -/
theorem choose1' {P : ℝ → Prop} (h : ∃ a, P a) {a : ℝ}
    (ha : a = ch1_1 h) :
    P a := by
  subst ha
  exact Classical.choose_spec (h)

/-- The 1-th chosen witness of a 2-fold existence statement. -/
def ch2_1 {P : ℝ → ℝ → Prop} (h : ∃ a b, P a b) : ℝ := Classical.choose (h)

/-- The 2-th chosen witness of a 2-fold existence statement. -/
def ch2_2 {P : ℝ → ℝ → Prop} (h : ∃ a b, P a b) : ℝ := Classical.choose (Classical.choose_spec (h))

/-- **The chosen witnesses of a 2-fold existence statement, at variables equal to them.** -/
theorem choose2' {P : ℝ → ℝ → Prop} (h : ∃ a b, P a b) {a b : ℝ}
    (ha : a = ch2_1 h) (hb : b = ch2_2 h) :
    P a b := by
  subst ha hb
  exact Classical.choose_spec (Classical.choose_spec (h))

/-- The 1-th chosen witness of a 6-fold existence statement. -/
def ch6_1 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f, P a b c d e f) : ℝ := Classical.choose (h)

/-- The 2-th chosen witness of a 6-fold existence statement. -/
def ch6_2 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f, P a b c d e f) : ℝ := Classical.choose (Classical.choose_spec (h))

/-- The 3-th chosen witness of a 6-fold existence statement. -/
def ch6_3 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f, P a b c d e f) : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec (h)))

/-- The 4-th chosen witness of a 6-fold existence statement. -/
def ch6_4 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f, P a b c d e f) : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h))))

/-- The 5-th chosen witness of a 6-fold existence statement. -/
def ch6_5 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f, P a b c d e f) : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h)))))

/-- The 6-th chosen witness of a 6-fold existence statement. -/
def ch6_6 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f, P a b c d e f) : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h))))))

/-- **The chosen witnesses of a 6-fold existence statement, at variables equal to them.** -/
theorem choose6' {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f, P a b c d e f) {a b c d e f : ℝ}
    (ha : a = ch6_1 h) (hb : b = ch6_2 h) (hc : c = ch6_3 h) (hd : d = ch6_4 h) (he : e = ch6_5 h) (hf : f = ch6_6 h) :
    P a b c d e f := by
  subst ha hb hc hd he hf
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h))))))

/-- The 1-th chosen witness of a 7-fold existence statement. -/
def ch7_1 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f g, P a b c d e f g) : ℝ := Classical.choose (h)

/-- The 2-th chosen witness of a 7-fold existence statement. -/
def ch7_2 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f g, P a b c d e f g) : ℝ := Classical.choose (Classical.choose_spec (h))

/-- The 3-th chosen witness of a 7-fold existence statement. -/
def ch7_3 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f g, P a b c d e f g) : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec (h)))

/-- The 4-th chosen witness of a 7-fold existence statement. -/
def ch7_4 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f g, P a b c d e f g) : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h))))

/-- The 5-th chosen witness of a 7-fold existence statement. -/
def ch7_5 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f g, P a b c d e f g) : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h)))))

/-- The 6-th chosen witness of a 7-fold existence statement. -/
def ch7_6 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f g, P a b c d e f g) : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h))))))

/-- The 7-th chosen witness of a 7-fold existence statement. -/
def ch7_7 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f g, P a b c d e f g) : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h)))))))

/-- **The chosen witnesses of a 7-fold existence statement, at variables equal to them.** -/
theorem choose7' {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : ∃ a b c d e f g, P a b c d e f g) {a b c d e f g : ℝ}
    (ha : a = ch7_1 h) (hb : b = ch7_2 h) (hc : c = ch7_3 h) (hd : d = ch7_4 h) (he : e = ch7_5 h) (hf : f = ch7_6 h) (hg : g = ch7_7 h) :
    P a b c d e f g := by
  subst ha hb hc hd he hf hg
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h)))))))

/-- The constant `cdl` of `layerPair_ItoV_R`. -/
def cdl : ℝ := ch2_1 (RetainedSmallField.layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The constant `Cdl` of `layerPair_ItoV_R`. -/
def Cdl : ℝ := ch2_2 (RetainedSmallField.layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The constant `cdl₂` of `domain_pair_admissible`. -/
def cdl₂ : ℝ := ch6_1 (RetainedSmallField.domain_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The constant `Cdl₂` of `domain_pair_admissible`. -/
def Cdl₂ : ℝ := ch6_2 (RetainedSmallField.domain_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The constant `c5` of `domain_pair_admissible`. -/
def c5 : ℝ := ch6_3 (RetainedSmallField.domain_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The constant `B2` of `domain_pair_admissible`. -/
def B2 : ℝ := ch6_4 (RetainedSmallField.domain_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The constant `ϱs` of `domain_pair_admissible`. -/
def ϱs : ℝ := ch6_5 (RetainedSmallField.domain_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The constant `Cj` of `domain_pair_admissible`. -/
def Cj : ℝ := ch6_6 (RetainedSmallField.domain_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀)

/-- The constant `c₀` of `VpairQ_fourth_concrete4`. -/
def c₀ : ℝ := ch7_1 (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀ hL11 P₀ hP₀ h h28 rM hrM)

/-- The constant `a` of `VpairQ_fourth_concrete4`. -/
def a : ℝ := ch7_2 (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀ hL11 P₀ hP₀ h h28 rM hrM)

/-- The constant `Cct` of `VpairQ_fourth_concrete4`. -/
def Cct : ℝ := ch7_3 (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀ hL11 P₀ hP₀ h h28 rM hrM)

/-- The constant `cr` of `VpairQ_fourth_concrete4`. -/
def cr : ℝ := ch7_4 (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀ hL11 P₀ hP₀ h h28 rM hrM)

/-- The constant `Cbr` of `VpairQ_fourth_concrete4`. -/
def Cbr : ℝ := ch7_5 (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀ hL11 P₀ hP₀ h h28 rM hrM)

/-- The constant `cd` of `VpairQ_fourth_concrete4`. -/
def cd : ℝ := ch7_6 (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀ hL11 P₀ hP₀ h h28 rM hrM)

/-- The constant `Cbd` of `VpairQ_fourth_concrete4`. -/
def Cbd : ℝ := ch7_7 (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀ hL11 P₀ hP₀ h h28 rM hrM)

/-- The constant `cG` of `chart_lieC`. -/
def cG : ℝ := ch1_1 (RetainedSmallField.chart_lieC G hG hGc hconn R₀ P₀ hP₀)

/-- The constant `ctG` of `chart_gauge_facts`. -/
def ctG : ℝ := ch1_1 (RetainedSmallField.chart_gauge_facts G hG hGc hconn R₀ hR₀ P₀ hP₀)

end LAc
end RetainedUnit
end CoreLean
