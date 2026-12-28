module

public import CoreLean.BondForm
public import CoreLean.LAStepCut
public import CoreLean.RemVgIII
public import CoreLean.SecondEntry19
public import CoreLean.LALocalI
public import CoreLean.LocalisedActionStatement
public import CoreLean.LAStepObjs
public import CoreLean.LAConn6
public import CoreLean.LAStepSum

@[expose] public section

/-! # The potential of the background of a step

BALABAN_CORE.tex, `prop:localised-action`: `𝐕(Y; A) = 𝐕_g + (𝐕_J + 𝐕_c)` at the background, for the objects of a step.
* `StepCouplings.cutT`, `cutβ` : the old terms and their coefficients at the scales `1 ≤ j ≤ n`, and `0` at the others;
  `value_cut` : the terms of `𝒯` do not change.
* `StepCouplings.exists_ref` : the coefficients of `cutT` at every scale `j ≤ k`, with reference lengths as in the parts
  (iii) and (iv).
* `bgPot` : the potential with its quadratic part and its rest.
The bounds, the identity, and the locality of `bgPot` are in `LABgClauses.lean`. -/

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

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

namespace StepCouplings

/-- **The old terms at the scales `1 ≤ j ≤ n`**, and `0` at the others. -/
def cutT (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (j : ℕ) : OldFamily 𝒢.Q j α₀ α₁ E₀ κ :=
  cutTerms hE₀ (1 ≤ j ∧ j ≤ n) (𝒞.T j)

/-- **The coefficients at the scales `1 ≤ j ≤ n`**, and `0` at the others. -/
def cutβ (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (j : ℕ) : ℝ := if 1 ≤ j ∧ j ≤ n then 𝒞.β j else 0

/-- The terms of `𝒯` read the families at the scales `1 ≤ j ≤ n` and at the points of `T^{(j)} ∩ X` only. -/
theorem value_cut (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) {τ : OldTerm 𝒢.S} (hτ : τ.Mem 𝒢.OD)
    (U : Config N (SequenceAverages.N0 𝒢.S)) :
    τ.value hG 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ U = τ.value hG 𝒢.OD (fun j => (𝒞.T j).E) 𝒞.β U := by
  cases τ with
  | triple j X z =>
    obtain ⟨h1, h2, hz, -, hzX, -⟩ := hτ
    exact ite_eq_left ⟨⟨h1, h2⟩, (𝒢.OD.Zs_sub j hz).1, hzX⟩
  | pair j z =>
    obtain ⟨h1, h2, -⟩ := hτ
    unfold OldTerm.value cutβ
    simp only [h1, h2, and_self, ite_true]

/-- **The coefficients of the cut terms at every scale `j ≤ k`** (see the module documentation). -/
theorem exists_ref (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hGc : IsClosed G.mats) (hP₀ : P₀.Good) (hsimple : SimpleLie hG)
    (hCt : 0 ≤ ρ.Ct) (hCs : 0 ≤ ρ.Cs) (hE₀ : 0 ≤ E₀) (hϱ : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb)
    (hMQ : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM) (h28 : 28 ≤ R₀.L) :
    ∃ (c_u : ∀ j (hj : j ≤ 𝒢.S.k), ZoneChart 𝒢.S 𝒢.Q univ j hj) (ℓr : ℕ → ℝ),
      (∀ j (hj : j ≤ 𝒢.S.k), Cover.IsRefCoefficient ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs 𝒢.S 𝒢.Q hj (c_u j hj) (𝒞.cutT hE₀ j)
        (𝒞.cutβ j / N) (ℓr j)) ∧
      ∀ m : Fin (n + 1), ∀ j, 32 * (ngR 𝒢.S m j * sp 𝒢.S.L 𝒢.S.k j) ≤ ℓr j := by
  have hLp := 𝒢.S.Lpos
  have hL28 : 28 ≤ 𝒢.S.L := 𝒢.L_eq ▸ h28
  have hL1 : (1 : ℝ) ≤ 𝒢.S.L := by exact_mod_cast hLp
  -- the reference lengths: `ℓ_r` at the scales `1 ≤ j ≤ n`, `ℓ_𝕋` at the others below `k`, and any large number above
  let big : ℕ → ℝ := fun j => ∑ m : Fin (n + 1), 32 * (ngR 𝒢.S m j * sp 𝒢.S.L 𝒢.S.k j)
  let ℓr : ℕ → ℝ := fun j => if 1 ≤ j ∧ j ≤ n then 𝒞.ℓr else if j ≤ 𝒢.S.k then ellT 𝒢.S.L 𝒢.S.mT else big j
  have hex : ∀ j (hj : j ≤ 𝒢.S.k), ∃ c : ZoneChart 𝒢.S 𝒢.Q univ j hj,
      Cover.IsRefCoefficient ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs 𝒢.S 𝒢.Q hj c (𝒞.cutT hE₀ j) (𝒞.cutβ j / N) (ℓr j) := by
    intro j hj
    by_cases hp : 1 ≤ j ∧ j ≤ n
    · obtain ⟨c, hc⟩ := 𝒞.ref j hp.1 hp.2 hj
      refine ⟨c, ?_⟩
      have e1 : 𝒞.cutβ j = 𝒞.β j := ite_eq_left hp
      have e2 : ℓr j = 𝒞.ℓr := ite_eq_left hp
      rw [e1, e2]
      exact isRefCoefficient_cutTerms 𝒢.Q hj c hE₀ hp (𝒞.T j) hc
    · obtain ⟨c⟩ := zone_chart_all hG hGc R₀ P₀ hP₀ 𝒢.S 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq hϱ hMQ hj
        (isCubeUnion_univ 𝒢.S 𝒢.S.mM 0)
      refine ⟨c, ?_⟩
      have e1 : 𝒞.cutβ j / N = 0 := by rw [show 𝒞.cutβ j = 0 from ite_eq_right hp, zero_div]
      have e2 : ℓr j = ellT 𝒢.S.L 𝒢.S.mT := (ite_eq_right hp).trans (ite_eq_left hj)
      rw [e1, e2]
      refine isRefCoefficient_zero hsimple 𝒢.Q hj c hCt hCs hE₀ _ ?_ le_rfl
      funext X q z
      exact ite_eq_right fun h => hp h.1
  choose c_u hc_u using hex
  refine ⟨c_u, ℓr, hc_u, fun m j => ?_⟩
  have hsp := Lattices.sp_pos (k := 𝒢.S.k) hLp j
  -- `L^{m_M + (m − j)}a_j ≤ Ma_n` for `j ≤ n`: it is `Ma_m` for `j ≤ m` and `Ma_j` for `j > m`
  have hle : j ≤ n → ngR 𝒢.S m j * sp 𝒢.S.L 𝒢.S.k j ≤ gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n := by
    intro hjn
    have hs : ∀ i ≤ n, (𝒢.S.L : ℝ) ^ 𝒢.S.mM * sp 𝒢.S.L 𝒢.S.k i ≤ gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n := fun i hi => by
      unfold gridSide; push_cast
      exact mul_le_mul_of_nonneg_left (sp_mono (S := 𝒢.S) hi) (by positivity)
    by_cases hjm : j ≤ (m : ℕ)
    · rw [← stepSide_eq_ngR 𝒢.S hjm]
      have h2 : StepCubes.stepSide 𝒢.S m = (𝒢.S.L : ℝ) ^ 𝒢.S.mM * sp 𝒢.S.L 𝒢.S.k m := by
        unfold StepCubes.stepSide; push_cast; rfl
      rw [h2]; exact hs _ (Nat.lt_succ_iff.1 m.2)
    · have h2 : ngR 𝒢.S m j = (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by
        unfold ngR; rw [Nat.sub_eq_zero_of_le (by omega), Nat.add_zero]
      rw [h2]; exact hs j hjn
  by_cases hp : 1 ≤ j ∧ j ≤ n
  · rw [show ℓr j = 𝒞.ℓr from ite_eq_left hp]
    exact (mul_le_mul_of_nonneg_left (hle hp.2) (by norm_num)).trans 𝒞.ℓr_ge
  by_cases hjk : j ≤ 𝒢.S.k
  · rw [show ℓr j = ellT 𝒢.S.L 𝒢.S.mT from (ite_eq_right hp).trans (ite_eq_left hjk)]
    by_cases hjn : j ≤ n
    · exact (mul_le_mul_of_nonneg_left (hle hjn) (by norm_num)).trans 𝒢.torus
    · -- `n < j ≤ k`: `Ma_j ≤ M` and `32M ≤ 2L^{m_𝕋}`
      have h2 : ngR 𝒢.S m j = (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by
        unfold ngR; rw [Nat.sub_eq_zero_of_le (by have := m.2; omega), Nat.add_zero]
      have h3 : sp 𝒢.S.L 𝒢.S.k j ≤ 1 := by
        refine (sp_mono (S := 𝒢.S) hjk).trans_eq ?_
        unfold sp eta
        exact mul_inv_cancel₀ (pow_ne_zero _ (by positivity))
      have hmM : 𝒢.S.mM + 1 ≤ 𝒢.S.mT := by
        by_contra hcon
        have h4 : 𝒢.S.L ^ 𝒢.S.mT ≤ 𝒢.S.L ^ 𝒢.S.mM := Nat.pow_le_pow_right hLp (by omega)
        have := 𝒢.wide
        omega
      have h5 : 28 * 𝒢.S.L ^ 𝒢.S.mM ≤ 𝒢.S.L ^ 𝒢.S.mT := by
        calc 28 * 𝒢.S.L ^ 𝒢.S.mM ≤ 𝒢.S.L * 𝒢.S.L ^ 𝒢.S.mM := Nat.mul_le_mul_right _ hL28
          _ = 𝒢.S.L ^ (𝒢.S.mM + 1) := (pow_succ' _ _).symm
          _ ≤ _ := Nat.pow_le_pow_right hLp hmM
      have h6 : (28 : ℝ) * (𝒢.S.L : ℝ) ^ 𝒢.S.mM ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mT := by exact_mod_cast h5
      have h7 : (𝒢.S.L : ℝ) ^ 𝒢.S.mM * sp 𝒢.S.L 𝒢.S.k j ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM :=
        mul_le_of_le_one_right (by positivity) h3
      have h8 : (0 : ℝ) ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by positivity
      rw [h2]; unfold ellT
      linarith only [h6, h7, h8]
  · rw [show ℓr j = big j from (ite_eq_right hp).trans (ite_eq_right hjk)]
    exact Finset.single_le_sum (f := fun m : Fin (n + 1) => 32 * (ngR 𝒢.S m j * sp 𝒢.S.L 𝒢.S.k j))
      (fun i _ => mul_nonneg (by norm_num) (mul_nonneg (zero_le_one.trans (ngR_ge_one 𝒢.S i j)) hsp.le))
      (Finset.mem_univ m)

end StepCouplings

/-! ### The potential -/

section Parts

/-! The parts of the potential, over a sequence `S`: the proofs in the types of the walks are then variables of the
definitions, and the terms are the ones of the lemmata on `VgQ` and `VconsQ` also after the definitions are unfolded. -/

variable {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM}
  {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S} {U : Config N (SequenceAverages.N0 S)}
  {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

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

/-- `𝐕_g(Y; A)` at the background, `C` the cells of `Y`. -/
def StepObjs.Vg {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  VgQ S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM g (yUnion S n)
    (Quad.move (S := TT) U (bgV hG (TT) U)) C A

/-- The form of `𝐕_g(Y; A)` at the background. -/
def StepObjs.VgF {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (A : Form1 N (nn (hS S) S.mT S.k n)) (μ ν : Fin 4) :
    (Site (nn (hS S) S.mT S.k n) → Mat) →L[ℂ] (Site (nn (hS S) S.mT S.k n) → Mat) →L[ℂ] ℂ :=
  VgQForm S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM g (yUnion S n)
    (Quad.move (S := TT) U (bgV hG (TT) U)) C A μ ν

/-- `𝐕_J(Y; A)` at the background. -/
def StepObjs.VJ {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (g : ℝ)
    (C : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  VJQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (rUnion S n) (Quad.move (S := TT) U (bgV hG (TT) U)) C A

/-- The part `𝐕_c(Y; A)` of the constituents at the background. -/
def StepObjs.Vc {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (OD : OldTermData S n)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (C : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  VconsQ S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM g
    (Quad.move (S := TT) U (bgV hG (TT) U)) (consK12 OD (oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset)
    (consK3 S n) (consCc S n mw hmw' hC hmn)
    (consKf (S := S) hG Q OD E β O.cZ U (bgHc Q (Nat.succ_le_of_lt hj) O.gg U)
      (bgΘc Q (Nat.succ_le_of_lt hj) O.gg U)) C A

end Parts

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC

section Pot

variable {rM γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM}
  {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}

/-- **The potential of the background** for the objects `O` of the step, a coupling `g`, families `E`, and coefficients
`β`: `𝐕 = 𝐕_g + (𝐕_J + 𝐕_c)`, the form of `𝐕_g`, and `𝐕'' = 𝐕_J + 𝐕_c`. -/
def bgPot {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ) (E : ℕ → TermFamily (N := N) 𝒢.S) (β : ℕ → ℝ) (Y : Set 𝒢.Tr) :
    Potential 𝒢 where
  V A := O.Vg hmn g (cellsOf 𝒢.S n hmn Y) A +
    (O.VJ g (cellsOf 𝒢.S n hmn Y) A + O.Vc 𝒢.OD hmn g E β (cellsOf 𝒢.S n hmn Y) A)
  Qf A := bondForm (O.VgF hmn g (cellsOf 𝒢.S n hmn Y) A)
  V'' A := O.VJ g (cellsOf 𝒢.S n hmn Y) A + O.Vc 𝒢.OD hmn g E β (cellsOf 𝒢.S n hmn Y) A

/-- The quadratic form of `bgPot`, over pairs of directions. -/
theorem bgPot_quad {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ) (E : ℕ → TermFamily (N := N) 𝒢.S) (β : ℕ → ℝ) (Y : Set 𝒢.Tr)
    (A : 𝒢.Fld) : (bgPot O hmn g E β Y).quad A =
      1 / 2 * ∑ μ, ∑ μ', O.VgF hmn g (cellsOf 𝒢.S n hmn Y) A μ μ' (A μ) (A μ') :=
  congrArg (1 / 2 * ·) (sum_bondForm (O.VgF hmn g (cellsOf 𝒢.S n hmn Y) A) A)

end Pot

end RetainedUnit
end CoreLean

end
