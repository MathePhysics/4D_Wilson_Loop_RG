module

public import CoreLean.StepDensity
public import CoreLean.WilsonLoop.Core.InnerPairs

@[expose] public section

/-!
# The inner integral at the background

`prop:inner-background` (Core, `BALABAN_CORE.tex`): the Gaussian integral over the inner field with the mean `a`, with the cut-offs of the sets
`{‖X‖ < t}` and the potentials `𝐕°`, is the Gaussian integral without the mean, times the exponential of the outer terms `𝐍^t` of the tail and of the
terms `𝖤^ã(X)` of the localised mean `ã`.

* `gamma_restr`: `Γ_S` is the restriction of `Γ` of a larger set of bonds.
* `ActStep.gaussExp`: the exponent `-½⟨g, Γ_S g⟩`; `ActStep.gaussExp_split`: the split of the exponent at `a = ã + e`.
* `ActStep.tailPot_cut`: the potentials `𝐕^t` depend on the inner field at the bonds with both ends in `Y` only.
* `ActStep.gauss_mul_meanInt`: the integral with a mean as an integral in the Lebesgue measure.
* `ActStep.inner_background`: the proposition.
-/

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid ComplexGauss
open CoreLean.WilsonLoop (cubeSet)

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}

omit [NeZero N] in
/-- The fine sites of the two ends of a bond of the lattice of the scale `n` have the distance `L^n` at most. -/
theorem dinf_ups_unit (hn : n ≤ S.k) (y : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4) :
    Blocks.dinf (SFCov.ups (hS S) S.mT S.k n (y + unit _ μ)) (SFCov.ups (hS S) S.mT S.k n y) ≤ S.L ^ n := by
  rw [ups_add_unit S hn]
  refine Blocks.dinf_le_iff.2 fun ν => ?_
  have e : SFBounds.ynext S n (SFCov.ups (hS S) S.mT S.k n y) μ ν - SFCov.ups (hS S) S.mT S.k n y ν =
      ((S.L ^ n : ℕ) : ZMod (SequenceAverages.N0 S)) * unit (SequenceAverages.N0 S) μ ν := add_sub_cancel_left _ _
  rw [e]
  by_cases h : ν = μ
  · subst h
    rw [show unit (SequenceAverages.N0 S) ν ν = 1 from Pi.single_eq_same _ _, mul_one]
    by_cases h2 : 2 * S.L ^ n ≤ SequenceAverages.N0 S
    · exact (by exact_mod_cast Blocks.cd_natCast_le h2 : Blocks.cd (((S.L ^ n : ℕ) : ZMod (SequenceAverages.N0 S))) = S.L ^ n).le
    · exact (Blocks.cd_le_half (N := SequenceAverages.N0 S) _).trans (Nat.div_le_of_le_mul (not_le.1 h2).le)
  · rw [show unit (SequenceAverages.N0 S) μ ν = 0 from Pi.single_eq_of_ne h _, mul_zero, Blocks.cd_zero]
    exact Nat.zero_le _

namespace ActStep

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {r : ℝ} {Φ : Quad (TT) N} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}

/-- **`Γ_S` is the restriction of `Γ`**: at a function on `S` they agree on `S`, and `Γ_S` vanishes off `S`. -/
theorem gamma_restr (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hSb : Sb ⊆ bStarO S n) {g : LBond (TT) → Mat} (hg : ∀ c, g c ∈ G.lieC)
    (hg0 : ∀ c ∉ ulpS S mw hmw hC Sb, g c = 0) {c : LBond (TT)} (hc : c ∈ ulpS S mw hmw hC Sb) :
    GB hG ΩD Φ σ Sb g c = GB hG ΩD Φ σ (bStarO S n) g c := by
  obtain ⟨K₁, h1, e1⟩ := A.exists_gamma h hSb
  obtain ⟨K₂, h2, e2⟩ := A.exists_gamma h' subset_rfl
  rw [← e1 g hg, ← e2 g hg]
  exact (Pi.hasSum.1 (h1 g) c).unique ((Pi.hasSum.1 (h2 g) c).congr_fun fun ι => (A.KΓ_sub hSb).2 ι Φ g hg0 c hc)

variable (hG Sb ΩD Φ σ) in
/-- **The exponent `-½⟨g, Γ_S g⟩`**. -/
def _root_.CoreLean.WalkFamilies.gaussExp (g : LBond (TT) → Mat) : ℂ := -(1 / 2) * ∑ c, ntr (g c * GB hG ΩD Φ σ Sb g c)

omit [NeZero N] in
/-- For functions with values in `𝔤` the pairing is the real form. -/
theorem _root_.CoreLean.WalkFamilies.sum_ntr_eq_formB {T : SeqDom} {μ ν : LBond T → Mat} (hμ : ∀ c, μ c ∈ G.lie) (hν : ∀ c, ν c ∈ G.lie) :
    ∑ c, ntr (μ c * ν c) = (formB μ ν : ℂ) := by
  unfold formB
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [(GaugeGroup.mem_lie_iff.1 (hμ c)).2]
  exact (Complex.conj_eq_iff_re.1 (conj_ntr_mul (GaugeGroup.mem_lie_iff.1 (hμ c)).2 (GaugeGroup.mem_lie_iff.1 (hν c)).2)).symm

/-- **The split of the exponent** at `a = ã + e`:
`-½⟨g + a, Γ(g + a)⟩ = -½⟨g + ã, Γ(g + ã)⟩ - ⟨g, Γe⟩ - ⟨ã, Γe⟩ - ½⟨e, Γe⟩` (`eq:localised-mean-split`). -/
theorem gaussExp_split (h : A.Bg Sb Φ σ) {g a' e : LBond (TT) → Mat} (hg : g ∈ realOn hG (ulpS S mw hmw hC Sb))
    (ha' : a' ∈ realOn hG (ulpS S mw hmw hC Sb)) (he : e ∈ realOn hG (ulpS S mw hmw hC Sb)) :
    gaussExp hG Sb ΩD Φ σ (g + (a' + e)) = gaussExp hG Sb ΩD Φ σ (g + a') + (-∑ c, ntr (g c * GB hG ΩD Φ σ Sb e c) +
      (-∑ c, ntr (a' c * GB hG ΩD Φ σ Sb e c) - 1 / 2 * ∑ c, ntr (e c * GB hG ΩD Φ σ Sb e c))) := by
  have hl : ∀ {μ}, μ ∈ realOn hG (ulpS S mw hmw hC Sb) → ∀ c, μ c ∈ G.lie := fun hμ => ((mem_realOn hG).1 hμ).2
  have hx := (realOn hG (ulpS S mw hmw hC Sb)).add_mem hg ha'
  have hsymm : ∑ c, ntr (e c * GB hG ΩD Φ σ Sb (g + a') c) = ∑ c, ntr ((g + a') c * GB hG ΩD Φ σ Sb e c) := by
    rw [sum_ntr_eq_formB (hl he) (h.real _ hx), sum_ntr_eq_formB (hl hx) (h.real _ he), ← h.symm _ he _ hx, formB_symm]
  have e1 : ∑ c, ntr ((g + (a' + e)) c * GB hG ΩD Φ σ Sb (g + (a' + e)) c) = ∑ c, ntr ((g + a') c * GB hG ΩD Φ σ Sb (g + a') c) +
      ∑ c, ntr ((g + a') c * GB hG ΩD Φ σ Sb e c) + (∑ c, ntr (e c * GB hG ΩD Φ σ Sb (g + a') c) + ∑ c, ntr (e c * GB hG ΩD Φ σ Sb e c)) := by
    rw [← add_assoc, map_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    show ntr (((g + a') c + e c) * (GB hG ΩD Φ σ Sb (g + a') c + GB hG ΩD Φ σ Sb e c)) = _
    rw [add_mul, mul_add, mul_add, ntr_add', ntr_add', ntr_add']
  have e2 : ∑ c, ntr ((g + a') c * GB hG ΩD Φ σ Sb e c) = ∑ c, ntr (g c * GB hG ΩD Φ σ Sb e c) + ∑ c, ntr (a' c * GB hG ΩD Φ σ Sb e c) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [show (g + a') c = g c + a' c from rfl, add_mul, ntr_add']
  unfold gaussExp
  rw [e1, hsymm, e2]
  ring

/-! ### The tail at the cut fields -/

/-- **The potentials `𝐕^t`** at the field cut to the bonds with both ends in `Y`. -/
theorem tailPot_cut (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {Y : Finset A.cubes.Idx} (hΦ : A.AdmOn Y Φ) {B : Fd N S n}
    (hB : ∀ b ∉ Sb, B b.1 b.2 = 0) (f : LBond (TT) → Mat) :
    A.tailPot Sb r Y Φ (A.lif (cut (S₀ S n Sb Y) B)) f = A.tailPot Sb r Y Φ (A.lif B) f := by
  obtain ⟨β, hβ⟩ := A.gammaTail_family (r := r) hγr hSb
  have hδ : 0 < F.δI / 2 / 2 := by linarith only [F.δI_pos]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun c _ => ?_)
  by_cases hk : ∃ b : Bd S n, key S n b = c.1
  · obtain ⟨b, hk⟩ := hk
    rw [A.lif_of_key _ hk, A.lif_of_key _ hk]
    show ntr ((if b ∈ S₀ S n Sb Y then B b.1 b.2 else 0) * _) = _
    by_cases hb0 : b ∈ S₀ S n Sb Y
    · rw [ite_eq_left hb0]
    rw [ite_eq_right hb0]
    by_cases hbS : b ∈ Sb
    · have hP : walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) Y Φ f c = 0 := by
        have h3 : cm c = SFCov.ups (hS S) S.mT S.k n b.2 := by
          show BlockFormDirichlet.LayerBump.initialFine (TT) c = _
          rw [← ups_crd_row S n mw hmw hC (Nat.lt_of_succ_le hj) c (congrArg (fun p => p.1) hk).symm,
            ← show levelPoint S n b.2 = c.1.2.1 from congrArg (fun p => p.2.1) hk]
          exact congrArg _ (RetainedInteriorStraddling.levelCoordinates S (Nat.lt_of_succ_le hj).le b.2)
        have hn : n ≤ S.k := Nat.le_of_succ_le hj
        have hin : ∀ y : Site (nn (hS S) S.mT S.k n), SFCov.ups (hS S) S.mT S.k n y ∈ cubeSet A.cubes Y → levelPoint S n y ∈ gset S n Y :=
          fun y hy => by rw [← ef_ups hn y]; exact (WilsonLoop.ef_mem_gset_iff hn).2 hy
        by_cases h1 : cm c ∈ cubeSet A.cubes Y
        · refine walkPot_eq_zero_of_near hβ A.hRM A.hsep hδ hΦ f (x := SFCov.ups (hS S) S.mT S.k n (b.2 + unit _ b.1)) ?_ fun h2 =>
            hb0 ⟨hbS, hin _ (h3 ▸ h1), hin _ h2⟩
          rw [h3]; exact dinf_ups_unit hn b.2 b.1
        · exact walkPot_eq_zero hβ A.hRM A.hsep hδ hΦ f fun h => h1 h.1
      exact (congrArg (fun P => ntr (0 * P)) hP).trans ((congrArg ntr ((zero_mul _).trans (mul_zero _).symm)).trans
        (congrArg (fun P => ntr (B b.1 b.2 * P)) hP).symm)
    · rw [hB b hbS]
  · have h0 : ∀ B' : Fd N S n, A.lif B' c = 0 := fun B' => Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => hk ⟨b, hb⟩
    rw [h0, h0]

/-- The potentials `𝐕^t` of the domains which do not meet `Λ` vanish, if the bonds of `S` have their first ends in `Λ`. -/
theorem tailPot_of_not_meets (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hSΛ : ∀ b ∈ Sb, levelPoint S n b.2 ∈ gset S (n + 1) Λ)
    {Y : Finset (scaleGrid S n).Idx} (hΦ : A.AdmOn Y Φ) (hY : ¬ Meets Λ Y) {fi : LBond (TT) → Mat}
    (hfi : ∀ c ∉ ulpS S mw hmw hC Sb, fi c = 0) (f : LBond (TT) → Mat) : A.tailPot Sb r Y Φ fi f = 0 := by
  obtain ⟨β, hβ⟩ := A.gammaTail_family (r := r) hγr hSb
  have hδ : 0 < F.δI / 2 / 2 := by linarith only [F.δI_pos]
  have h0 : ntr (0 : Mat) = 0 := map_zero (ntrL (N := N))
  refine neg_eq_zero.2 (Finset.sum_eq_zero fun c _ => ?_)
  by_cases hc : c ∈ ulpS S mw hmw hC Sb
  · refine Eq.trans (congrArg (fun P => ntr (fi c * P)) ?_) (by rw [mul_zero, h0])
    by_cases hconn : (scaleGrid S n).Conn Y
    · refine walkPot_eq_zero hβ A.hRM A.hsep hδ hΦ f fun ⟨h1, _⟩ => hY ⟨hconn, ?_⟩
      obtain ⟨b, hb, hk⟩ := hc
      have hn : n ≤ S.k := Nat.le_of_succ_le hj
      have h3 : S.ef (cm (S := TT) c) = levelPoint S n b.2 := by
        rw [← ef_ups hn b.2]
        refine congrArg _ ?_
        show BlockFormDirichlet.LayerBump.initialFine (TT) c = _
        rw [← ups_crd_row S n mw hmw hC (Nat.lt_of_succ_le hj) c (congrArg (fun p => p.1) hk).symm,
          ← show levelPoint S n b.2 = c.1.2.1 from congrArg (fun p => p.2.1) hk]
        exact congrArg _ (RetainedInteriorStraddling.levelCoordinates S (Nat.lt_of_succ_le hj).le b.2)
      exact ⟨_, h3 ▸ (WilsonLoop.ef_mem_gset_iff hn).2 h1, hSΛ b hb⟩
    · exact congrFun (walkPot_of_not_isConn (g := A.cubes) (Y := Y) hconn Φ f) c
  · rw [hfi c hc, zero_mul, h0]

/-! ### The integral with a mean in the Lebesgue measure -/

/-- The field with given coordinates, as data. -/
theorem lif_fldR (x : Cix hG (A.uS Sb) → ℝ) : A.lif (fldR hG (A.uS Sb) x) = cvec hG (A.uS Sb) (cV x) := funext fun c => by
  by_cases hk : ∃ b : Bd S n, key S n b = c.1
  · obtain ⟨b, hk⟩ := hk
    rw [A.lif_of_key _ hk, fldR_of_eq x hk]
  · rw [cvec_of_notMem hG _ fun hc => hk (by obtain ⟨b, -, hb⟩ := hc; exact ⟨b, hb⟩)]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => hk ⟨b, hb⟩

/-- The field with given coordinates vanishes at the bonds which do not belong to `S`. -/
theorem fldR_off (hSb : Sb ⊆ bStarO S n) (x : Cix hG (A.uS Sb) → ℝ) {b : Bd S n} (hb : b ∉ Sb) :
    (fldR hG (A.uS Sb) x : Fd N S n) b.1 b.2 = 0 := by
  unfold fldR
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with hk
  · refine cvec_of_notMem hG _ fun hc => hb ?_
    obtain ⟨b', hb', hk'⟩ := hc
    rwa [key_injective (Nat.le_of_succ_le hj) (show key S n b = key S n b' from hk.trans hk'.symm)]
  · rfl

/-- The coordinates of a mean are those of its data. -/
theorem cvec_mS {m : Fd N S n} (hm : ∀ κ y, m κ y ∈ G.lie) : cvec hG (A.uS Sb) (cV (A.mS Sb m)) = restrBonds (A.uS Sb) (A.lif m) := by
  have hlie : ∀ c ∈ A.uS Sb, A.lif m c ∈ G.lie := fun c hc => by
    obtain ⟨b, -, hb⟩ := hc
    rw [A.lif_of_key m hb]; exact hm _ _
  have hreal : cV (A.mS Sb m) = cco hG (A.uS Sb) (A.lif m) := funext fun i => by
    show ((ntr (eb hG i.2 * A.lif m i.1.1)).re : ℂ) = ntr (eb hG i.2 * A.lif m i.1.1)
    exact ntr_eb_real hG i.2 (hlie _ i.1.2)
  rw [hreal]
  exact cvec_cco hG fun c hc => (GaugeGroup.mem_lie_iff.1 (hlie c hc)).1

/-- The exponent in the coordinates. -/
theorem gaussExp_cvec (h : A.Bg Sb Φ σ) (hSb : Sb ⊆ bStarO S n) (x : Cix hG (A.uS Sb) → ℝ) :
    ((Real.exp (-(1 / 2) * (x ⬝ᵥ (mreal hG (ulpS S mw hmw hC Sb) (GB hG ΩD Φ σ Sb) *ᵥ x))) : ℝ) : ℂ) =
      Complex.exp (gaussExp hG Sb ΩD Φ σ (cvec hG (A.uS Sb) (cV x))) := by
  obtain ⟨Sq, hSq, -⟩ := bg_ops A h hSb
  have hx := cvec_realOn hG (A.uS Sb) x
  have e : x ⬝ᵥ (mreal hG (ulpS S mw hmw hC Sb) (GB hG ΩD Φ σ Sb) *ᵥ x) =
      formB (cvec hG (A.uS Sb) (cV x)) (GB hG ΩD Φ σ Sb (cvec hG (A.uS Sb) (cV x))) :=
    (formB_cvec hG (R := A.uS Sb) _ _).symm.trans (congrArg (formB _) (cvec_mreal hG hSq x))
  unfold gaussExp
  rw [sum_ntr_eq_formB ((mem_realOn hG).1 hx).2 (h.real _ hx), ← e, Complex.ofReal_exp]
  push_cast
  rfl

variable {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {Gm : Type*} {κ E₀ ε t : ℝ}

/-- **The integral with a mean as an integral in the Lebesgue measure**: the Gaussian integral times `eq:data-mean-integral`. -/
theorem gauss_mul_meanInt (h : A.Bg Sb Φ σ) (hSb : Sb ⊆ bStarO S n) (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ ε t) (l : Pr) (m : Fd N S n) :
    ((∫ x : EuclideanSpace ℝ (Cix hG (A.uS Sb)),
        Real.exp (-(1 / 2) * (WithLp.ofLp x ⬝ᵥ (mreal hG (ulpS S mw hmw hC Sb) (GB hG ΩD Φ σ Sb) *ᵥ WithLp.ofLp x))) : ℝ) : ℂ) *
        A.meanInt d ∅ Φ σ l m =
      ∫ x : EuclideanSpace ℝ (Cix hG (A.uS Sb)), Complex.exp (gaussExp hG Sb ΩD Φ σ (cvec hG (A.uS Sb) (cV (A.mS Sb m + WithLp.ofLp x)))) *
        d.full ∅ l (fldR hG (A.uS Sb) (WithLp.ofLp x)) := by
  obtain ⟨Sq, hSq, -⟩ := bg_ops A h hSb
  have hP := mreal_posDef hG _ hSq h.symm h.pos
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Cix hG (A.uS Sb)), v = WithLp.toLp 2 (A.mS Sb m) := ⟨_, rfl⟩
  have hmap : A.bgMm Φ σ Sb m = (ProbabilityTheory.multivariateGaussian 0 (mreal hG (ulpS S mw hmw hC Sb) (GB hG ΩD Φ σ Sb))⁻¹).map
      (MeasurableEquiv.addLeft (-v)) := by
    unfold ActStep.bgMm ProbabilityTheory.multivariateGaussian
    rw [Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), ← hv]
    refine congrArg (fun f => Measure.map f _) (funext fun x => ?_)
    show _ = -v + (0 + _)
    rw [zero_add]
  obtain ⟨Fu, hF⟩ : ∃ Fu : EuclideanSpace ℝ (Cix hG (A.uS Sb)) → ℂ, Fu = fun x => d.full ∅ l (fldR hG (A.uS Sb) (WithLp.ofLp x)) := ⟨_, rfl⟩
  have hI : A.meanInt d ∅ Φ σ l m =
      ∫ x, Fu (-v + x) ∂(ProbabilityTheory.multivariateGaussian 0 (mreal hG (ulpS S mw hmw hC Sb) (GB hG ΩD Φ σ Sb))⁻¹) := by
    rw [hF]
    unfold ActStep.meanInt
    rw [hmap]
    exact integral_map_equiv _ _
  rw [hI]
  refine (gauss_integral hP fun x => Fu (-v + x)).trans ((integral_add_left_eq_self (fun x : EuclideanSpace ℝ (Cix hG (A.uS Sb)) =>
    ((Real.exp (-(1 / 2) * (WithLp.ofLp x ⬝ᵥ (mreal hG (ulpS S mw hmw hC Sb) (GB hG ΩD Φ σ Sb) *ᵥ WithLp.ofLp x))) : ℝ) : ℂ) * Fu (-v + x)) v).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
  refine congrArg₂ (· * ·) ((A.gaussExp_cvec h hSb _).trans ?_) ((congrArg Fu (neg_add_cancel_left v x)).trans (congrFun hF x))
  rw [hv]
  rfl

/-! ### The mean at the background -/

/-- The localised mean is real on the bonds of `S`, at the background and a real outer field. -/
theorem localMean_realOn (h : A.Bg Sb Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {f : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lie) :
    A.localMean Sb r Φ f ∈ realOn hG (ulpS S mw hmw hC Sb) := by
  have hr1 := A.r1_of (α := 1 / 4) (δ := F.δI) (by linarith only [F.δI_pos])
  have hadm : ∀ c, Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (nearSet r F.RW (cm c)) Φ := fun c =>
    h.good.1.mono (Set.subset_univ _)
  refine (mem_realOn hG).2 ⟨funext fun c => ?_, fun c => (A.localMean_mem hγr hSb hr1 (hadm c)).2 h.conj hf⟩
  rw [restr_apply]
  split_ifs with hc
  · rfl
  · exact ((A.localMean_hasSum hγr hSb hr1 (hadm c) f).unique (hasSum_zero.congr_fun fun ι => A.meanK_off (Φ := Φ) (f := f) ι.1 hc)).symm

/-- The mean is real on the bonds of `S`, at the background and a real outer field. -/
theorem IsInnerMean.realOn (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    {f a : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lie) (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a) : a ∈ realOn hG (ulpS S mw hmw hC Sb) := by
  have hr1 := A.r1_of (α := 1 / 4) (δ := F.δI) (by linarith only [F.δI_pos])
  refine (mem_realOn hG).2 ⟨ha.supp, fun c => GaugeGroup.mem_lie_iff.2 ⟨ha.mem c, ?_⟩⟩
  have hs := Pi.hasSum.1 (ha.hasSum A h h' hγr hSb hr1 fun c => (GaugeGroup.mem_lie_iff.1 (hf c)).1) c
  exact (hs.matrix_conjTranspose.congr_fun fun ι => (A.meanK_herm h.conj ι (fun c => (GaugeGroup.mem_lie_iff.1 (hf c)).2) c).symm).unique hs

/-- **The exponent at the mean `a` and at the localised mean `ã`** (the identity in the proof of `prop:inner-background`): they differ by the
potentials `𝐕^t` and `𝐍^t`. -/
theorem gaussExp_tail (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {f a g : LBond (TT) → Mat}
    (hf : ∀ c, f c ∈ G.lie) (ha : IsInnerMean (ΩD := ΩD) hG Sb Φ σ f a) (hg : g ∈ realOn hG (ulpS S mw hmw hC Sb)) :
    gaussExp hG Sb ΩD Φ σ (g + a) = gaussExp hG Sb ΩD Φ σ (g + A.localMean Sb r Φ f) +
      (∑ Y, A.tailPot Sb r Y Φ g f + ∑ Y, A.tailOuterPot Sb r Y Φ f) := by
  have hfC : ∀ c, f c ∈ G.lieC := fun c => (GaugeGroup.mem_lie_iff.1 (hf c)).1
  have h1 := A.localMean_realOn (r := r) h hγr hSb hf
  have h2 := (realOn hG (ulpS S mw hmw hC Sb)).sub_mem (ha.realOn A h h' hγr hSb hf) h1
  have hoff : ∀ {μ : LBond (TT) → Mat}, μ ∈ realOn hG (ulpS S mw hmw hC Sb) → ∀ c ∉ ulpS S mw hmw hC Sb, μ c = 0 := fun hμ c hc => by
    rw [← ((mem_realOn hG).1 hμ).1, restr_apply, ite_eq_right hc]
  have hGB : ∀ {μ : LBond (TT) → Mat}, μ ∈ realOn hG (ulpS S mw hmw hC Sb) →
      ∑ c, ntr (μ c * GB hG ΩD Φ σ Sb (a - A.localMean Sb r Φ f) c) = ∑ c, ntr (μ c * GB hG ΩD Φ σ (bStarO S n) (a - A.localMean Sb r Φ f) c) :=
    fun {μ} hμ => Finset.sum_congr rfl fun c _ => by
      by_cases hc : c ∈ ulpS S mw hmw hC Sb
      · rw [A.gamma_restr h h' hSb (fun c => (GaugeGroup.mem_lie_iff.1 (((mem_realOn hG).1 h2).2 c)).1) (hoff h2) hc]
      · rw [hoff hμ c hc, zero_mul, zero_mul]
  have e := A.gaussExp_split h hg h1 h2
  rw [add_sub_cancel, hGB hg, hGB h1, hGB h2] at e
  rw [A.sum_tailPot h h' hγr hSb hfC ha (hoff hg), A.sum_tailOuterPot h h' hγr hSb hfC ha]
  exact e

/-- **`prop:inner-background`** (`eq:inner-background`). The parameter `λ` is a point at which the pair is the background and the outer field is
real; `a` is the mean of the inner field. -/
theorem inner_background [FiniteDimensional ℂ Pr] {CA T₂ η : ℝ} {U : Config N (SequenceAverages.N0 (TT))} {w : Pr → QuadCoord hG (S := TT)}
    {f : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ} (h : A.IsInnerSystem Sb r Finset.univ 𝓛 CA t T₂ η U w f) (hγr : 0 ≤ F.γr)
    (hSb : Sb ⊆ bStarO S n) (hSΛ : ∀ b ∈ Sb, levelPoint S n b.2 ∈ gset S (n + 1) Λ) {cA Cr εV' : ℝ}
    (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) {V₀ : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ} (ht : 0 < t) (hη : 0 ≤ η)
    (hP : IsPot G Λ Sb 𝓛 κ E₀ ε (5 / 3 * t) (A.innerV Sb r Finset.univ U w f V₀)) (hcond : ActCond F S cA CA κ εV' (4 / 3 * t))
    (hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → (potData ht hP).ShiftBd μ εV')
    (hθ : thM F N Cr ((S.L : ℝ) ^ S.mM) η ≤ 1) (hκ₂ : 10 * PolymerGrid.kappa2 ≤ κ)
    (hε : 2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) ≤
      PolymerGrid.c7 * Real.exp (-(33 / 10 * κ))) {l : Pr} (hl : l ∈ 𝓛) (hB : A.Bg Sb (pt hG U (w l)) σ)
    (hB' : A.Bg (bStarO S n) (pt hG U (w l)) σ) (hf : ∀ c, f l c ∈ G.lie) {a : LBond (TT) → Matrix (Fin N) (Fin N) ℂ}
    (ha : IsInnerMean (ΩD := ΩD) hG Sb (pt hG U (w l)) σ (f l) a) :
    ∫ x : EuclideanSpace ℝ (Cix hG (A.uS Sb)), Complex.exp (gaussExp hG Sb ΩD (pt hG U (w l)) σ (cvec hG (A.uS Sb) (cV (WithLp.ofLp x)) + a)) *
        (((∏ b ∈ Finset.univ.filter (· ∈ Sb), if ‖(fldR hG (A.uS Sb) (WithLp.ofLp x) : Fd N S n) b.1 b.2‖ < t then (1 : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (∑ Y ∈ Finset.univ.filter (Meets Λ), V₀ Y l (cut (S₀ S n Sb Y) (fldR hG (A.uS Sb) (WithLp.ofLp x))))) =
      ((∫ x : EuclideanSpace ℝ (Cix hG (A.uS Sb)), Real.exp (-(1 / 2) *
        (WithLp.ofLp x ⬝ᵥ (mreal hG (ulpS S mw hmw hC Sb) (GB hG ΩD (pt hG U (w l)) σ Sb) *ᵥ WithLp.ofLp x))) : ℝ) : ℂ) *
        Complex.exp (∑ Y, A.tailOuterPot Sb r Y (pt hG U (w l)) (f l) +
          ∑ X ∈ Finset.univ.filter fun X => (scaleGrid S (n + 1)).Conn X, A.innerE Sb r Finset.univ U w f ht hP l X) := by
  have hk := PolymerGrid.kappa2_nonneg
  have hM := h.isMean hγr hSb ht.le hη
  have hr := A.localMean_realOn (r := r) hB hγr hSb hf
  have hrl := ((mem_realOn hG).1 hr).2
  -- the mean is real at `λ`
  have hreal : ∀ κ y, (A.meanFd Sb r Finset.univ (pt hG U (w l)) (f l) κ y)ᴴ = A.meanFd Sb r Finset.univ (pt hG U (w l)) (f l) κ y := fun κ y => by
    rcases A.meanFd_cases (r := r) hSb Finset.univ (pt hG U (w l)) (f l) (κ, y) with ⟨-, c, -, e⟩ | ⟨-, e⟩
    · rw [show A.meanFd Sb r Finset.univ (pt hG U (w l)) (f l) κ y = _ from e]; exact (GaugeGroup.mem_lie_iff.1 (hrl c)).2
    · rw [show A.meanFd Sb r Finset.univ (pt hG U (w l)) (f l) κ y = _ from e]; exact Matrix.conjTranspose_zero
  have hν : (fun κ y => (-(Complex.I / 2)) • (A.meanFd Sb r Finset.univ (pt hG U (w l)) (f l) κ y -
      (A.meanFd Sb r Finset.univ (pt hG U (w l)) (f l) κ y)ᴴ) : Fd N S n) = 0 := funext fun κ => funext fun y => by
    rw [hreal, sub_self, smul_zero]; rfl
  obtain ⟨m, hm⟩ : ∃ m : Fd N S n, m = fun κ y => (1 / 2 : ℂ) • (A.meanFd Sb r Finset.univ (pt hG U (w l)) (f l) κ y +
      (A.meanFd Sb r Finset.univ (pt hG U (w l)) (f l) κ y)ᴴ) := ⟨_, rfl⟩
  have hm' : m = A.meanFd Sb r Finset.univ (pt hG U (w l)) (f l) := by
    rw [hm]
    funext κ y
    rw [hreal, ← two_smul ℂ, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hml : ∀ κ y, m κ y ∈ G.lie := fun κ y => by rw [hm]; exact hM.m_lie l hl κ y
  -- its coordinates are those of `ã`
  have hmS : cvec hG (A.uS Sb) (cV (A.mS Sb m)) = A.localMean Sb r (pt hG U (w l)) (f l) := by
    rw [A.cvec_mS hml, ← ((mem_realOn hG).1 hr).1]
    funext c
    rw [restr_apply, restr_apply]
    split_ifs with hc'
    · obtain ⟨b, hb, hkb⟩ := hc'
      have huniv : ∀ x : Tor (ellT S.L S.mT), x ∈ gset S (n + 1) Finset.univ := fun x => by
        obtain ⟨C, hC'⟩ := cubesAt_nonempty (S := S) hj x
        exact Set.mem_iUnion₂.2 ⟨C, Finset.mem_univ C, (Finset.mem_filter.1 hC').2⟩
      rw [A.lif_of_key m hkb, hm']
      by_cases hact : b ∈ A.actIn Sb r Finset.univ
      · exact (ite_eq_left hact).trans (A.unl_of_key _ hkb)
      · exact (ite_eq_right hact).trans (A.localMean_eq_zero hγr hSb (hB.good.1.mono (Set.subset_univ _)) fun c' hc' hd =>
          absurd (show b ∈ A.actIn Sb r Finset.univ from ⟨⟨hb, huniv _, huniv _⟩, c, hkb, c', hc', hd⟩) hact).symm
    · rfl
  obtain ⟨-, L, -, -, -, hL1, hL2⟩ := mean_log A hc h.U_mem hSb h.isOpen h.w_holo (potData ht hP) (cutOne_potData ht hP) hcond hsh hM
    hc.2.2.2.1 hθ (κr := 11 / 10 * κ) (by linarith only [hk, hκ₂]) (by linarith only [hk, hκ₂])
    (by rwa [show -3 * (11 / 10 * κ) = -(33 / 10 * κ) by ring]) h.adm hl hSΛ hν hB
  have hE : ∑ X ∈ Finset.univ.filter (fun X => (scaleGrid S (n + 1)).Conn X), A.innerE Sb r Finset.univ U w f ht hP l X = L 1 := hL2.symm
  rw [hE, Complex.exp_add, hL1, mul_left_comm]
  have hG' := A.gauss_mul_meanInt hB hSb (potData ht hP) l m
  rw [hm] at hG'
  rw [hG', ← hm, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨y, hy⟩ : ∃ y, y = WithLp.ofLp x := ⟨_, rfl⟩
  have hg := cvec_realOn hG (A.uS Sb) y
  have hadd : cvec hG (A.uS Sb) (cV (A.mS Sb m + y)) = cvec hG (A.uS Sb) (cV y) + A.localMean Sb r (pt hG U (w l)) (f l) := by
    have e1 : cV (A.mS Sb m + y) = cV (A.mS Sb m) + cV y := funext fun i => by simp [cV]
    rw [e1, ← hmS, add_comm]
    exact (cvecL hG (A.uS Sb)).map_add (cV y) (cV (A.mS Sb m))
  have hadmY : ∀ Y : Finset (scaleGrid S n).Idx, A.AdmOn Y (pt hG U (w l)) := fun Y => hB.good.1.mono (Set.subset_univ _)
  -- the potentials of the tail at the cut fields
  have htail : ∑ Y ∈ Finset.univ.filter (Meets Λ), A.tailV Sb r Finset.univ U w f Y l (cut (S₀ S n Sb Y) (fldR hG (A.uS Sb) y)) =
      ∑ Y, A.tailPot Sb r Y (pt hG U (w l)) (cvec hG (A.uS Sb) (cV y)) (f l) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_
    split_ifs with hY
    · refine (ite_eq_left (Finset.subset_univ _)).trans ((A.tailPot_cut hγr hSb (hadmY Y) (fun b hb => A.fldR_off hSb y hb) (f l)).trans ?_)
      rw [A.lif_fldR]
    · exact (A.tailPot_of_not_meets hγr hSb hSΛ (hadmY Y) hY (fun c hc' => cvec_of_notMem hG _ hc') (f l)).symm
  show Complex.exp (gaussExp hG Sb ΩD (pt hG U (w l)) σ (cvec hG (A.uS Sb) (cV (WithLp.ofLp x)) + a)) * _ =
    Complex.exp _ * (Complex.exp (gaussExp hG Sb ΩD (pt hG U (w l)) σ (cvec hG (A.uS Sb) (cV (A.mS Sb m + WithLp.ofLp x)))) *
      (((∏ b ∈ Finset.univ.filter (· ∈ Sb), if ‖(fldR hG (A.uS Sb) (WithLp.ofLp x) : Fd N S n) b.1 b.2‖ < t then (1 : ℝ) else 0 : ℝ) : ℂ) *
        (Complex.exp (∑ Y ∈ Finset.univ.filter (Meets Λ), (V₀ Y l (cut (S₀ S n Sb Y) (fldR hG (A.uS Sb) (WithLp.ofLp x))) +
        A.tailV Sb r Finset.univ U w f Y l (cut (S₀ S n Sb Y) (fldR hG (A.uS Sb) (WithLp.ofLp x))))) * 1)))
  rw [← hy, hadd, A.gaussExp_tail (r := r) hB hB' hγr hSb hf ha hg, Finset.sum_add_distrib, htail, Complex.exp_add, Complex.exp_add,
    Complex.exp_add, mul_one]
  ring

end ActStep

end WalkFamilies
end CoreLean

end
