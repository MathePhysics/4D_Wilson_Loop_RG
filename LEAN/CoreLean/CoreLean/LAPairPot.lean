module

public import CoreLean.BondForm
public import CoreLean.RemVgIII
public import CoreLean.LAPairDef
public import CoreLean.LocalisedActionStatement
public import CoreLean.LAStepObjs
public import CoreLean.LAStepSum
public import CoreLean.LAConsKfGauge

@[expose] public section

/-! # The potential of a pair of a step

BALABAN_CORE.tex, `prop:localised-action`(ii): the potential of `Y` at a pair `r` on `Y` is the one of a representative
of a pair `q` on a set `Z ⊃ Y^∼` with the restriction `r`. The choice is made here: the data `PairData` of `r` are a set
`Z`, a pair `q` on `Z`, a representative of `q` with a chart, and a gauge transformation `u` with values in `G` such that
the restriction of `q^u` to `Y` is `r`; the potential is `𝐕(Y; q, Ad_{u⁻¹}A)`. With the transformation in the data the
invariance under gauge transformations is the independence of the potential from the data (`VspaceDef_gaugeZ`), and no
representative of the transformed pair is needed.
* `StepObjs.withCube` : the objects of a step with other charts and gauges of the cubes.
* `Potential.rotate` : the potential `A ↦ W(Ad_{u⁻¹}A)` with its form and its rest; `rotate_quad`, `rotate_bounds`.
* `PairData`, `StepObjs.pairPotAt`, `pairPot`.
* `restrictPairTo_rel` : two data of one pair are related as in `VspaceDef_gaugeZ`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Rotated potentials -/

section Rotate

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

/-- **The potential `A ↦ W(Ad_uA)`**, with its form and its rest. -/
def Potential.rotate (W : Potential 𝒢) (u : Site (SequenceAverages.N0 𝒢.S) → GLN) : Potential 𝒢 where
  V A := W.V (𝒢.adField u A)
  Qf A b b' := (W.Qf (𝒢.adField u A) b b').bilinearComp (AdL (u (SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n b.2)))
    (AdL (u (SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n b'.2)))
  V'' A := W.V'' (𝒢.adField u A)

theorem Potential.rotate_quad (W : Potential 𝒢) (u : Site (SequenceAverages.N0 𝒢.S) → GLN) (A : 𝒢.Fld) :
    (W.rotate u).quad A = W.quad (𝒢.adField u A) := rfl

/-- `‖Ad_uA‖ = ‖A‖` for `u` with values in `G`. -/
theorem StepGeometry.norm_adField {u : Site (SequenceAverages.N0 𝒢.S) → GLN} (hu : ∀ x, u x ∈ G.carrier) (A : 𝒢.Fld) :
    ‖𝒢.adField u A‖ = ‖A‖ := by
  have h : ∀ μ x, ‖𝒢.adField u A μ x‖ = ‖A μ x‖ := fun μ x => SmallPlaquettes.norm_Ad_unitary G (hu _) _
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => ?_
    rw [h]; exact (norm_le_pi_norm (A μ) x).trans (norm_le_pi_norm A μ)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => ?_
    rw [← h]; exact (norm_le_pi_norm (𝒢.adField u A μ) x).trans (norm_le_pi_norm (𝒢.adField u A) μ)

/-- `Ad_uA` is a field if `A` is one. -/
theorem StepGeometry.IsField.adField {g εf : ℝ} {A : 𝒢.Fld} (h : 𝒢.IsField g εf A)
    {u : Site (SequenceAverages.N0 𝒢.S) → GLN} (hu : ∀ x, u x ∈ G.carrier) (hle : G.carrier ≤ G.complexified) :
    𝒢.IsField g εf (𝒢.adField u A) where
  supp μ x hx := by
    show Ad _ (A μ x) = 0
    rw [h.supp μ x hx]
    exact map_zero (AdL _)
  lieC μ x := GaugeGroup.Ad_mem_lieC hG (hle (hu _)) (h.lieC μ x)
  small := by rw [StepGeometry.norm_adField hu]; exact h.small

/-- **The bounds of a rotated potential are those of the potential.** -/
theorem Potential.rotate_bounds {W : Potential 𝒢} {u : Site (SequenceAverages.N0 𝒢.S) → GLN}
    (hu : ∀ x, u x ∈ G.carrier) {Y : Set 𝒢.Tr} {C₁₀ E₀ εf : ℝ} {q : ℕ} {A : 𝒢.Fld}
    (h : W.Bounds Y C₁₀ E₀ εf q (𝒢.adField u A)) : (W.rotate u).Bounds Y C₁₀ E₀ εf q A where
  eq := h.eq
  symm b b' X X' := h.symm b b' _ _
  form b b' := by
    refine le_trans ?_ (h.form b b')
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (ContinuousLinearMap.opNorm_nonneg _) fun X X' => ?_
    have h1 := (W.Qf (𝒢.adField u A) b b').le_opNorm₂ (Ad (u (SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n b.2)) X)
      (Ad (u (SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n b'.2)) X')
    rwa [SmallPlaquettes.norm_Ad_unitary G (hu _), SmallPlaquettes.norm_Ad_unitary G (hu _)] at h1
  rest := h.rest

end Rotate

/-! ### Two data of one pair -/

omit [NeZero N] in
/-- `(q^u)^v = q^{vu}`. -/
theorem gaugePair_gaugePair {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    (u v : Site (SequenceAverages.N0 S) → GLN) :
    gaugePair S v (gaugePair S u q) = gaugePair S (fun x => v x * u x) q := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · obtain ⟨⟨μ, x⟩, hb⟩ := b
    show v x * pairConfig S (gaugePair S u q) μ x * (v (x + unit _ μ))⁻¹ =
      v x * u x * pairConfig S q μ x * (v (x + unit _ μ) * u (x + unit _ μ))⁻¹
    rw [pairConfig_gaugePair (S := S) q u hb]
    show v x * (u x * pairConfig S q μ x * (u (x + unit _ μ))⁻¹) * (v (x + unit _ μ))⁻¹ = _
    group
  · obtain ⟨⟨μ, x⟩, hb⟩ := b
    show Ad (v x) (formValue S X (gaugePair S u q).2 μ x) = Ad (v x * u x) (formValue S X q.2 μ x)
    have e : formValue S X (gaugePair S u q).2 μ x = Ad (u x) (formValue S X q.2 μ x) := dite_eq_left hb
    rw [e, ← Ad_mul]

omit [NeZero N] in
/-- **Two pairs with one restriction after gauge transformations**: if `q^u` and `q'^{u'}` have the same restriction to
`Y`, then so do `q^{u'⁻¹u}` and `q'`. -/
theorem restrictPairTo_rel {S : SeqDom} {Y Z Z' : Set (Tor (ellT S.L S.mT))} (hYZ : Y ⊆ Z) (hYZ' : Y ⊆ Z')
    {q : PairOn (N := N) S Z} {q' : PairOn (N := N) S Z'} {u u' : Site (SequenceAverages.N0 S) → GLN}
    (h : restrictPairTo S Z Y (gaugePair S u q) = restrictPairTo S Z' Y (gaugePair S u' q')) :
    restrictPairTo S Z Y (gaugePair S (fun x => (u' x)⁻¹ * u x) q) = restrictPairTo S Z' Y q' := by
  have h2 := congrArg (gaugePair S fun x => (u' x)⁻¹) h
  rw [← restrictPairTo_gaugePair hYZ, ← restrictPairTo_gaugePair hYZ', gaugePair_gaugePair, gaugePair_gaugePair] at h2
  refine h2.trans (congrArg (restrictPairTo S Z' Y) ?_)
  rw [show (fun x => (u' x)⁻¹ * u' x) = fun x => ((fun _ => 1 : Site (SequenceAverages.N0 S) → GLN) x)⁻¹ * 1 from
    funext fun x => by simp]
  rw [← gaugePair_gaugePair q' (fun _ => 1) (fun x => ((fun _ => 1 : Site (SequenceAverages.N0 S) → GLN) x)⁻¹)]
  have h3 := gaugePair_inv (S := S) q' (fun _ => (1 : GLN))
  simp only [_root_.inv_one] at h3 ⊢
  exact h3

/-! ### The potential over a sequence -/

section Parts

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ C₁₇' : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb

/-- **The objects of a step with other charts and gauges of the cubes.** -/
def StepObjs.withCube {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1)
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αb αb (baseSite S m k.1))
    (cube : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      BgCube Q U αb C₁₇' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (cc m k) (gg m k)) :
    StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇' :=
  { O with cc := cc, gg := gg, cube := cube }

/-- **The data of a pair `r` on the set `Y`** (see the module documentation), for the sets `Z` with the property `PZ` and the pairs
which have, with their real parts, the property `PA`; the
chart is on the set of the cells `C`, which is `Y`. -/
structure PairData (hG : G.LieInput) (S : SeqDom) (n : ℕ) (Q : PairSetting hG S) (hj : n < S.k) (hmc : Q.mc ≤ S.mM)
    (hRS : 27 ≤ S.R) (mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (PZ : Set (Tor (ellT S.L S.mT)) → Prop)
    (PA : ∀ Z : Set (Tor (ellT S.L S.mT)), PairOn (N := N) S Z → SupportedConfig S (fineSet S Z) N → Prop) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (Y : Set (Tor (ellT S.L S.mT))) (r : PairOn (N := N) S Y) (α₀ α₁ : ℝ) where
  Z : Set (Tor (ellT S.L S.mT))
  hZ : PZ Z
  q : PairOn (N := N) S Z
  u : Site (SequenceAverages.N0 S) → GLN
  hu : ∀ x, u x ∈ G.carrier
  hq : restrictPairTo S Z Y (gaugePair S u q) = r
  c : SpaceChoice hG S n Q hj hmc hRS (centreYc S n mw hmw' hC C) q α₀ α₁
  lie : LieCQuad G (formValue S Z c.A'X, c.K, c.ψ, (repQuad S n mw hmw' hC q c.Ux c.K c.ψ c.p).p)
  arg : PA Z q c.Ux

/-- **The choice of the data of a pair**: data with the trivial gauge transformation, if there are such data. -/
def PairData.pick {hmc : Q.mc ≤ S.mM} {hRS : 27 ≤ S.R} {PZ : Set (Tor (ellT S.L S.mT)) → Prop}
    {PA : ∀ Z : Set (Tor (ellT S.L S.mT)), PairOn (N := N) S Z → SupportedConfig S (fineSet S Z) N → Prop} {C : Finset (Tor (ellT (TT).L (TT).mT))}
    {Y : Set (Tor (ellT S.L S.mT))} {r : PairOn (N := N) S Y} {α₀ α₁ : ℝ}
    (h : Nonempty (PairData hG S n Q hj hmc hRS mw hmw' hC PZ PA C Y r α₀ α₁)) :
    PairData hG S n Q hj hmc hRS mw hmw' hC PZ PA C Y r α₀ α₁ :=
  if h1 : ∃ D : PairData hG S n Q hj hmc hRS mw hmw' hC PZ PA C Y r α₀ α₁, ∀ x, D.u x = 1 then h1.choose else h.some

theorem PairData.pick_u {hmc : Q.mc ≤ S.mM} {hRS : 27 ≤ S.R} {PZ : Set (Tor (ellT S.L S.mT)) → Prop}
    {PA : ∀ Z : Set (Tor (ellT S.L S.mT)), PairOn (N := N) S Z → SupportedConfig S (fineSet S Z) N → Prop} {C : Finset (Tor (ellT (TT).L (TT).mT))}
    {Y : Set (Tor (ellT S.L S.mT))} {r : PairOn (N := N) S Y} {α₀ α₁ : ℝ}
    (h : Nonempty (PairData hG S n Q hj hmc hRS mw hmw' hC PZ PA C Y r α₀ α₁))
    (D : PairData hG S n Q hj hmc hRS mw hmw' hC PZ PA C Y r α₀ α₁) (hD : ∀ x, D.u x = 1) : ∀ x, (PairData.pick h).u x = 1 := by
  have h1 : ∃ D : PairData hG S n Q hj hmc hRS mw hmw' hC PZ PA C Y r α₀ α₁, ∀ x, D.u x = 1 := ⟨D, hD⟩
  have e : PairData.pick h = h1.choose := dite_eq_left h1
  rw [e]
  exact h1.choose_spec

/-- `𝐕(Y; q, A)` for the objects `O` and gauges `gp` of the cubes. -/
def StepObjs.PV {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {αg₀ αg₁ : ℝ}
    (gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αg₀ αg₁ (baseSite S m k.1))
    (hmc : Q.mc ≤ S.mM) (hRS : 27 ≤ S.R) (OD : OldTermData S n) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    {Z : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S Z) (α₀ α₁ : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  VspaceDef S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM g Q hj hmc hRS OD E β O.cZ gp
    (consK12 OD (oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset) C q α₀ α₁ A

/-- `𝐕_g(Y; Φ, A)` at a quadruple `Φ`. -/
def StepObjs.PVg {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ) (C : Finset (Tor (ellT (TT).L (TT).mT))) (Φ : Quad (TT) N)
    (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  VgQ S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM g (yUnion S n) Φ C A

/-- The form of `𝐕_g(Y; Φ, A)`. -/
def StepObjs.PVgF {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ) (C : Finset (Tor (ellT (TT).L (TT).mT))) (Φ : Quad (TT) N)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (μ ν : Fin 4) :
    (Site (nn (hS S) S.mT S.k n) → Mat) →L[ℂ] (Site (nn (hS S) S.mT S.k n) → Mat) →L[ℂ] ℂ :=
  VgQForm S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM g (yUnion S n) Φ C A μ ν

end Parts

/-! ### The potential of a pair -/

section Pot

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC

variable {rM γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM}
  {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}

/-- The restrictions of the pair `q` with the real part `U` to the domains in `Y` are arguments of the classes of the old terms. -/
def StepCouplings.args {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (Y : Set 𝒢.Tr) (Z : Set 𝒢.Tr)
    (q : PairOn (N := N) 𝒢.S Z) (U : SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N) : Prop := PairArgs 𝒢.OD 𝒞.T Y q U

/-- **The potential at a representative `c` of the pair `q` on `Z`**: `𝐕`, the form of `𝐕_g`, and `𝐕'' = 𝐕 − 𝐕_g`. -/
def pairPotAt {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {αg₀ αg₁ : ℝ}
    (gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αg₀ αg₁ (baseSite 𝒢.S m k.1))
    (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ)
    (E : ℕ → TermFamily (N := N) 𝒢.S) (β : ℕ → ℝ) (C : Finset (Tor (ellT (TT).L (TT).mT))) {Z : Set 𝒢.Tr}
    (q : PairOn (N := N) 𝒢.S Z) {α₀ α₁ : ℝ}
    (c : SpaceChoice hG 𝒢.S n 𝒢.Q hj hmc hRS (centreYc 𝒢.S n mw hmw' hC C) q α₀ α₁) : Potential 𝒢 where
  V A := O.PV gp hmc hRS 𝒢.OD hmn g E β C q α₀ α₁ A
  Qf A := bondForm (O.PVgF hmn g C (repQuad 𝒢.S n mw hmw' hC q c.Ux c.K c.ψ c.p) A)
  V'' A := O.PV gp hmc hRS 𝒢.OD hmn g E β C q α₀ α₁ A - O.PVg hmn g C (repQuad 𝒢.S n mw hmw' hC q c.Ux c.K c.ψ c.p) A

/-- **The potential of `Y` at the pair `r` on `Y`** (see the module documentation), and `0` if `r` has no data. -/
def pairPot {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {αg₀ αg₁ : ℝ}
    (gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αg₀ αg₁ (baseSite 𝒢.S m k.1))
    (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ)
    (E : ℕ → TermFamily (N := N) 𝒢.S) (β : ℕ → ℝ) (α₀ α₁ : ℝ)
    (PA : ∀ Z : Set 𝒢.Tr, PairOn (N := N) 𝒢.S Z → SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N → Prop) (Y : Set 𝒢.Tr)
    (r : PairOn (N := N) 𝒢.S Y) : Potential 𝒢 :=
  if h : Nonempty (PairData hG 𝒢.S n 𝒢.Q hj hmc hRS mw hmw' hC (fun Z => 𝒢.ZCond Z ∧ 𝒢.YIn Y Z) PA (cellsOf 𝒢.S n hmn Y) Y r
      α₀ α₁) then
    (pairPotAt O gp hmc hRS hmn g E β (cellsOf 𝒢.S n hmn Y) (PairData.pick h).q (PairData.pick h).c).rotate
      (fun x => ((PairData.pick h).u x)⁻¹)
  else ⟨0, 0, 0⟩

end Pot

end RetainedUnit
end CoreLean

end
